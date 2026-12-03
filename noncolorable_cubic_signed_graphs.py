#!/usr/bin/env python3
"""
Exhaustive classification of noncolorable 2-connected cubic signed graphs
of order at most 10, up to switching isomorphism.

Requires: Python 3.9+ and NetworkX 3.x
Install with: python -m pip install "networkx>=3.0"

The enumeration is based on Petersen's 1-factor theorem: every
2-connected cubic graph has a perfect matching, whose complement is
a 2-factor.  The possible 2-factor cycle types on at most 10 vertices
are enumerated below.
"""

from __future__ import annotations

from itertools import combinations
from collections import defaultdict
import networkx as nx


MAX_ORDER = 10

EXPECTED_UNDERLYING_TYPES = {4: 1, 6: 2, 8: 5, 10: 18}
EXPECTED_SIGNATURE_COUNTS = {4: 8, 6: 32, 8: 160, 10: 1152}
EXPECTED_EXCEPTION_NAMES = {
    "K4+": (4, 4),
    "Prism": (6, 2),
    "Diamond-pair": (8, 4),
    "G3": (8, 2),
    "Cube": (8, 0),
    "Petersen": (10, 0),
}


def cycle_partitions(n: int, least: int = 3):
    """Nondecreasing partitions of n into parts of size at least 3."""
    if n == 0:
        yield ()
        return
    for k in range(least, n + 1):
        for tail in cycle_partitions(n - k, k):
            yield (k,) + tail


def perfect_matchings(vertices):
    """Generate every perfect matching of a finite ordered vertex set."""
    vertices = tuple(vertices)
    if not vertices:
        yield ()
        return
    first = vertices[0]
    for j in range(1, len(vertices)):
        second = vertices[j]
        rest = vertices[1:j] + vertices[j + 1 :]
        for matching in perfect_matchings(rest):
            yield ((first, second),) + matching


def fixed_two_factor(n: int, cycle_type):
    """Return a fixed labelled 2-factor with the prescribed cycle type."""
    edges = set()
    start = 0
    for length in cycle_type:
        cycle = list(range(start, start + length))
        for i in range(length):
            edges.add(tuple(sorted((cycle[i], cycle[(i + 1) % length]))))
        start += length
    assert start == n
    return edges


def underlying_cubic_representatives(n: int):
    """
    Generate all 2-connected cubic graphs of order n up to isomorphism.

    Every 2-connected cubic graph has a perfect matching.  Its complement
    is a 2-factor, so after an isomorphism it occurs among the graphs
    generated from one fixed 2-factor of the same cycle type.
    """
    candidates = set()

    for cycle_type in cycle_partitions(n):
        factor_edges = fixed_two_factor(n, cycle_type)
        for matching in perfect_matchings(range(n)):
            matching_edges = {tuple(sorted(e)) for e in matching}
            if factor_edges & matching_edges:
                continue
            candidates.add(tuple(sorted(factor_edges | matching_edges)))

    representatives = []
    # WL hashes are used only to form buckets.  Isomorphism is always
    # decided by NetworkX's exact GraphMatcher, not by the hash.
    buckets = defaultdict(list)

    for edge_list in sorted(candidates):
        graph = nx.Graph()
        graph.add_nodes_from(range(n))
        graph.add_edges_from(edge_list)

        if not nx.is_biconnected(graph):
            continue

        h = nx.weisfeiler_lehman_graph_hash(graph)
        if any(nx.is_isomorphic(graph, old) for old in buckets[h]):
            continue

        buckets[h].append(graph)
        representatives.append(graph)

    return representatives, len(candidates)


def deterministic_spanning_tree_edges(graph):
    """A deterministic BFS spanning tree."""
    root = min(graph.nodes())
    seen = {root}
    queue = [root]
    tree = set()

    while queue:
        u = queue.pop(0)
        for v in sorted(graph.neighbors(u)):
            if v not in seen:
                seen.add(v)
                queue.append(v)
                tree.add(tuple(sorted((u, v))))

    if len(seen) != graph.number_of_nodes():
        raise ValueError("The underlying graph is not connected.")
    return tree


def fundamental_cycles(graph, tree_edges):
    """Edge lists of the fundamental cycles determined by a spanning tree."""
    tree = nx.Graph()
    tree.add_nodes_from(graph.nodes())
    tree.add_edges_from(tree_edges)

    cycles = []
    for edge in sorted(tuple(sorted(e)) for e in graph.edges()):
        if edge in tree_edges:
            continue
        u, v = edge
        path = nx.shortest_path(tree, u, v)
        cycle_edges = [
            tuple(sorted((path[i], path[i + 1])))
            for i in range(len(path) - 1)
        ]
        cycle_edges.append(edge)
        cycles.append(cycle_edges)

    return cycles


def signatures_normalized_by_switching(graph):
    """
    Enumerate exactly one signature from each switching class on this
    fixed labelled graph: all edges of a fixed spanning tree are positive.
    """
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    tree_edges = deterministic_spanning_tree_edges(graph)
    chords = [e for e in edges if e not in tree_edges]

    for mask in range(1 << len(chords)):
        signature = {e: +1 for e in edges}
        for i, edge in enumerate(chords):
            if (mask >> i) & 1:
                signature[edge] = -1
        yield mask, signature, tree_edges


def circular_distance(a: int, b: int) -> int:
    d = (a - b) % 6
    return min(d, 6 - d)


def edge_constraint(sign: int, a: int, b: int) -> bool:
    d = circular_distance(a, b)
    return d >= 2 if sign == +1 else d <= 1


def has_circular_3_coloring(graph, signature) -> bool:
    """
    Complete backtracking decision procedure for circular 3-colorability.
    A global translation lets us fix the first vertex to color 0.
    """
    vertices = sorted(graph.nodes())
    assigned = {vertices[0]: 0}

    def available_colors(v):
        result = []
        for color in range(6):
            valid = True
            for u in graph.neighbors(v):
                if u in assigned:
                    edge = tuple(sorted((u, v)))
                    if not edge_constraint(signature[edge], assigned[u], color):
                        valid = False
                        break
            if valid:
                result.append(color)
        return result

    def search():
        if len(assigned) == len(vertices):
            return True

        best_vertex = None
        best_domain = None
        best_uncolored_degree = -1

        for v in vertices:
            if v in assigned:
                continue
            domain = available_colors(v)
            if not domain:
                return False

            uncolored_degree = sum(
                1 for u in graph.neighbors(v) if u not in assigned
            )
            if (
                best_domain is None
                or len(domain) < len(best_domain)
                or (
                    len(domain) == len(best_domain)
                    and uncolored_degree > best_uncolored_degree
                )
            ):
                best_vertex = v
                best_domain = domain
                best_uncolored_degree = uncolored_degree

        for color in best_domain:
            assigned[best_vertex] = color
            if search():
                return True
            del assigned[best_vertex]

        return False

    return search()


def switching_isomorphic(graph1, signature1, graph2, signature2) -> bool:
    """
    Test signed isomorphism up to switching.

    Two signatures are switching equivalent exactly when they give the
    same sign to every cycle.  It is enough to compare the signs on a
    fundamental cycle basis under each underlying graph isomorphism.
    """
    if graph1.number_of_nodes() != graph2.number_of_nodes():
        return False
    if graph1.number_of_edges() != graph2.number_of_edges():
        return False

    tree_edges = deterministic_spanning_tree_edges(graph1)
    basis = fundamental_cycles(graph1, tree_edges)
    matcher = nx.algorithms.isomorphism.GraphMatcher(graph1, graph2)

    for mapping in matcher.isomorphisms_iter():
        preserves_cycle_signs = True

        for cycle in basis:
            sign1 = 1
            sign2 = 1
            for edge in cycle:
                sign1 *= signature1[edge]
                image_edge = tuple(sorted((mapping[edge[0]], mapping[edge[1]])))
                sign2 *= signature2[image_edge]

            if sign1 != sign2:
                preserves_cycle_signs = False
                break

        if preserves_cycle_signs:
            return True

    return False


def number_of_triangles(graph) -> int:
    return sum(
        1
        for a, b, c in combinations(sorted(graph.nodes()), 3)
        if graph.has_edge(a, b)
        and graph.has_edge(b, c)
        and graph.has_edge(c, a)
    )


def exception_name(graph) -> str:
    key = (graph.number_of_nodes(), number_of_triangles(graph))
    for name, expected in EXPECTED_EXCEPTION_NAMES.items():
        if key == expected:
            return name
    return f"unidentified graph with invariant {key}"


def main():
    all_bad_classes = []
    total_signatures = 0

    print("Enumerating 2-connected cubic graphs of orders 4, 6, 8, and 10.")
    print("All signatures are normalized so that a fixed spanning tree is positive.\n")

    for n in (4, 6, 8, 10):
        representatives, candidate_count = underlying_cubic_representatives(n)

        if len(representatives) != EXPECTED_UNDERLYING_TYPES[n]:
            raise AssertionError(
                f"Order {n}: expected {EXPECTED_UNDERLYING_TYPES[n]} "
                f"underlying graph types, found {len(representatives)}."
            )

        order_bad = []
        signature_count = 0

        for graph in representatives:
            for _mask, signature, _tree in signatures_normalized_by_switching(graph):
                signature_count += 1
                if not has_circular_3_coloring(graph, signature):
                    order_bad.append((graph, signature))

        total_signatures += signature_count

        if signature_count != EXPECTED_SIGNATURE_COUNTS[n]:
            raise AssertionError(
                f"Order {n}: expected {EXPECTED_SIGNATURE_COUNTS[n]} "
                f"normalized signatures, found {signature_count}."
            )

        print(
            f"n={n}: {len(representatives)} underlying graph types; "
            f"{signature_count} switching-normalized signatures; "
            f"{len(order_bad)} noncolorable signatures."
        )

        # Remove duplicates under signed isomorphism (including switching).
        for graph, signature in order_bad:
            if not any(
                switching_isomorphic(graph, signature, old_graph, old_signature)
                for old_graph, old_signature in all_bad_classes
            ):
                all_bad_classes.append((graph, signature))

    named = {}
    for graph, signature in all_bad_classes:
        name = exception_name(graph)
        if name in named:
            raise AssertionError(f"Two distinct classes have the same name {name}.")
        named[name] = (graph, signature)

    if set(named) != set(EXPECTED_EXCEPTION_NAMES):
        raise AssertionError(
            "The resulting exceptional classes do not match the six expected "
            f"types. Found: {sorted(named)}"
        )

    print(f"\nTotal normalized signatures tested: {total_signatures}")
    print("The noncolorable signed cubic graphs, up to switching isomorphism, are:")
    for name in EXPECTED_EXCEPTION_NAMES:
        graph, signature = named[name]
        negative_edges = sorted(e for e, sign in signature.items() if sign == -1)
        print(
            f"  {name}: |V|={graph.number_of_nodes()}, "
            f"|E|={graph.number_of_edges()}, "
            f"triangles={number_of_triangles(graph)}, "
            f"negative edges in the chosen tree-normalized representative={negative_edges}"
        )

    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
