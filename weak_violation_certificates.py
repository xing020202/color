#!/usr/bin/env python3
"""
Verify the one-edge weak-violation property for the six signed graphs
in F \\ {K4+} from the manuscript.

For every graph F in {K4-star, Prism, Dia, G3, Cube, Petersen}
and every edge e of F, the program finds a map phi: V(F) -> Z_6
such that every edge of F-e is circularly 3-satisfied and e is
weakly violated:
    positive e: d_6(phi(u), phi(v)) = 1;
    negative e: d_6(phi(u), phi(v)) = 2.

Requires: Python 3.9+ and NetworkX 3.x
Install with: python -m pip install "networkx>=3.0"
"""

from __future__ import annotations

from itertools import combinations
import networkx as nx


def edge_key(u, v):
    return tuple(sorted((u, v)))


def make_signed_graph(vertices, positive_edges, negative_edges):
    graph = nx.Graph()
    graph.add_nodes_from(vertices)
    signature = {}

    for u, v in positive_edges:
        e = edge_key(u, v)
        if e in signature:
            raise ValueError(f"Duplicate edge {e}.")
        graph.add_edge(*e)
        signature[e] = +1

    for u, v in negative_edges:
        e = edge_key(u, v)
        if e in signature:
            raise ValueError(f"Edge {e} is listed with two signs.")
        graph.add_edge(*e)
        signature[e] = -1

    if graph.number_of_edges() != len(signature):
        raise AssertionError("The signature does not cover every edge.")
    if not nx.is_connected(graph):
        raise AssertionError("Each exceptional graph must be connected.")
    if max(dict(graph.degree()).values()) > 3:
        raise AssertionError("An exceptional graph is not subcubic.")

    return graph, signature


def exceptional_graphs():
    graphs = {}

    # The signed subdivision (K_4^*,-): only Ds is negative.
    graphs["K4-star"] = make_signed_graph(
        ["A", "B", "C", "D", "s"],
        [
            ("A", "B"), ("A", "C"), ("B", "C"),
            ("A", "D"), ("B", "D"), ("C", "s"),
        ],
        [("D", "s")],
    )

    # Signed triangular prism, with the signs shown in Figure 1.
    graphs["Prism"] = make_signed_graph(
        ["A", "B", "C", "a", "b", "c"],
        [
            ("A", "B"), ("B", "C"), ("C", "A"),
            ("a", "b"), ("c", "a"),
            ("B", "b"), ("C", "c"),
        ],
        [("b", "c"), ("A", "a")],
    )

    # Two positive diamonds joined by a negative top edge
    # and a positive bottom edge.
    graphs["Dia"] = make_signed_graph(
        ["T1", "L1", "R1", "B1", "T2", "L2", "R2", "B2"],
        [
            ("T1", "L1"), ("T1", "R1"), ("L1", "R1"),
            ("L1", "B1"), ("R1", "B1"),
            ("T2", "L2"), ("T2", "R2"), ("L2", "R2"),
            ("L2", "B2"), ("R2", "B2"),
            ("B1", "B2"),
        ],
        [("T1", "T2")],
    )

    # The graph G_3: positive outer cycle and three positive chords,
    # with c_8c_4 as the unique negative edge.
    c = [f"c{i}" for i in range(1, 9)]
    graphs["G3"] = make_signed_graph(
        c,
        [
            ("c1", "c8"), ("c8", "c7"), ("c7", "c6"), ("c6", "c5"),
            ("c5", "c4"), ("c4", "c3"), ("c3", "c2"), ("c2", "c1"),
            ("c1", "c3"), ("c2", "c6"), ("c5", "c7"),
        ],
        [("c8", "c4")],
    )

    # Signed cube, with negative edges CD, bc, and Aa.
    graphs["Cube"] = make_signed_graph(
        ["A", "B", "C", "D", "a", "b", "c", "d"],
        [
            ("A", "B"), ("B", "C"), ("D", "A"),
            ("a", "b"), ("c", "d"), ("d", "a"),
            ("B", "b"), ("C", "c"), ("D", "d"),
        ],
        [("C", "D"), ("b", "c"), ("A", "a")],
    )

    # Signed Petersen graph: the outer 5-cycle and all spokes are positive;
    # the inner 5-cycle adcbea is negative.
    graphs["Petersen"] = make_signed_graph(
        ["A", "B", "D", "E", "C", "a", "b", "d", "e", "c"],
        [
            ("A", "B"), ("B", "D"), ("D", "E"), ("E", "C"), ("C", "A"),
            ("A", "a"), ("B", "b"), ("C", "c"), ("D", "d"), ("E", "e"),
        ],
        [
            ("a", "d"), ("d", "c"), ("c", "b"), ("b", "e"), ("e", "a"),
        ],
    )

    return graphs


def circular_distance(a, b):
    d = (a - b) % 6
    return min(d, 6 - d)


def ordinary_edge_is_satisfied(sign, color_u, color_v):
    d = circular_distance(color_u, color_v)
    return d >= 2 if sign == +1 else d <= 1


def has_circular_3_coloring(graph, signature):
    """Complete backtracking test for a circular 3-coloring of the graph."""
    vertices = sorted(graph.nodes(), key=str)
    assigned = {vertices[0]: 0}

    def domain(v):
        result = []
        for color in range(6):
            if all(
                ordinary_edge_is_satisfied(
                    signature[edge_key(u, v)], assigned[u], color
                )
                for u in graph.neighbors(v)
                if u in assigned
            ):
                result.append(color)
        return result

    def search():
        if len(assigned) == len(vertices):
            return True

        best_v = None
        best_domain = None
        best_degree = -1

        for v in vertices:
            if v in assigned:
                continue
            choices = domain(v)
            if not choices:
                return False
            degree = sum(1 for u in graph.neighbors(v) if u not in assigned)
            if (
                best_domain is None
                or len(choices) < len(best_domain)
                or (len(choices) == len(best_domain) and degree > best_degree)
            ):
                best_v, best_domain, best_degree = v, choices, degree

        for color in best_domain:
            assigned[best_v] = color
            if search():
                return True
            del assigned[best_v]

        return False

    return search()


def find_weak_violation_coloring(graph, signature, deleted_edge):
    """
    Find a coloring of F-e, viewed as an assignment on V(F), for which
    the deleted edge e is weakly violated.

    The deleted edge is not required to satisfy its ordinary constraint;
    instead, its endpoints are required to have distance 1 (positive e)
    or distance 2 (negative e).
    """
    e = edge_key(*deleted_edge)
    sign = signature[e]
    required_distance = 1 if sign == +1 else 2
    vertices = sorted(graph.nodes(), key=str)

    # A global translation of all colors preserves every distance.
    assigned = {vertices[0]: 0}

    def pair_is_allowed(u, v, color_u, color_v):
        edge = edge_key(u, v)
        distance = circular_distance(color_u, color_v)

        if edge == e:
            return distance == required_distance
        return ordinary_edge_is_satisfied(signature[edge], color_u, color_v)

    def domain(v):
        choices = []
        for color in range(6):
            valid = True
            for u in graph.neighbors(v):
                if u in assigned and not pair_is_allowed(
                    u, v, assigned[u], color
                ):
                    valid = False
                    break

            # The deleted edge is still in graph, so it is checked above
            # with the special weak-violation relation.
            if valid:
                choices.append(color)
        return choices

    def search():
        if len(assigned) == len(vertices):
            return True

        best_v = None
        best_domain = None
        best_degree = -1

        for v in vertices:
            if v in assigned:
                continue
            choices = domain(v)
            if not choices:
                return False

            degree = sum(1 for u in graph.neighbors(v) if u not in assigned)
            if (
                best_domain is None
                or len(choices) < len(best_domain)
                or (len(choices) == len(best_domain) and degree > best_degree)
            ):
                best_v, best_domain, best_degree = v, choices, degree

        for color in best_domain:
            assigned[best_v] = color
            if search():
                return True
            del assigned[best_v]

        return False

    if not search():
        return None

    # Independently verify the returned assignment edge by edge.
    if len(assigned) != graph.number_of_nodes():
        raise AssertionError("The search returned an incomplete assignment.")

    for u, v in graph.edges():
        edge = edge_key(u, v)
        distance = circular_distance(assigned[u], assigned[v])

        if edge == e:
            if distance != required_distance:
                raise AssertionError("The deleted edge is not weakly violated.")
        elif not ordinary_edge_is_satisfied(
            signature[edge], assigned[u], assigned[v]
        ):
            raise AssertionError(f"An edge other than {e} is not satisfied: {edge}")

    return dict(assigned)


def main():
    graphs = exceptional_graphs()
    total_edges = 0

    print("Checking the six signed graphs in F \\ {K4+}.")
    print("For each edge e, the output colors satisfy F-e and weakly violate e.\n")

    for name, (graph, signature) in graphs.items():
        if has_circular_3_coloring(graph, signature):
            raise AssertionError(f"{name} is colorable; the input signature is wrong.")

        edges = sorted(
            (edge_key(u, v) for u, v in graph.edges()),
            key=lambda e: (str(e[0]), str(e[1])),
        )
        total_edges += len(edges)

        print(
            f"{name}: |V|={graph.number_of_nodes()}, "
            f"|E|={graph.number_of_edges()} -- verified noncolorable."
        )

        for e in edges:
            coloring = find_weak_violation_coloring(graph, signature, e)
            if coloring is None:
                raise AssertionError(f"No weak-violation coloring found for {name}, {e}.")

            colors = ", ".join(
                f"{v}={coloring[v]}" for v in sorted(graph.nodes(), key=str)
            )
            sign_text = "+" if signature[e] == +1 else "-"
            distance = circular_distance(coloring[e[0]], coloring[e[1]])

            print(
                f"  e={e} ({sign_text}), d_6={distance}: "
                f"({colors})"
            )

    print(f"\nAll {total_edges} edge-deletion certificates have been verified.")
    print("All assertions passed.")


if __name__ == "__main__":
    main()
