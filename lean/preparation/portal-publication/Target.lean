import Mathlib

-- Source: "A set $S$ of vertices of a finite simple graph dominates the graph if
-- each vertex is in $S$ or has a neighbor in $S$."
def wishpool_dominates {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

-- Source: "$\ds(H)$ for the number of all dominating subsets of $H$".
noncomputable def wishpool_domCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  {S : Finset V | wishpool_dominates G S}.ncard

-- Source: $g_{m,n}=\ds(P_m\square P_n)$.
noncomputable def wishpool_g (m n : ℕ) : ℕ :=
  wishpool_domCount (SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n))

-- Lemma (Block injection): g_{M,N} ≥ g_{a,b}^{⌊M/a⌋⌊N/b⌋} for all positive a,b,M,N.
-- (ℕ division here is exactly the floor ⌊M/a⌋ of the source.)
def wishpool_target_prop : Prop :=
  ∀ a b M N : ℕ, 0 < a → 0 < b → 0 < M → 0 < N →
    wishpool_g a b ^ ((M / a) * (N / b)) ≤ wishpool_g M N
