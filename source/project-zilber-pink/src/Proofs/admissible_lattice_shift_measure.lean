module

public import Proofs.matrix_right_invertibility

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

structure ring_like_structure_on_relation extends admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)
  pointwise_bound : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  map_preserves : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  inf_map_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.preimage_2 t ∈ C ι
  sum_submodule_mem_2 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.sum_submodule T ∈ C (ι ⊕ κ)
  nat_poly_bound_growth_bound_predicates : ℝ → ∀ {ι : Type} [Fintype ι], tomatroid_structure_entropy_decomposition_determinant_4.Sub ι → tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
  power_in_span : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, nat_poly_bound_growth_bound_predicates t S ∈ C ι
  h_power_shift : ∀ t {ι} [Fintype ι] (A : L ι), nat_poly_bound_growth_bound_predicates t A.1 = (shift (-t) ι A).1
  infl_bound_via : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, nat_poly_bound_growth_bound_predicates t S ≤ S
  join_shift : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, nat_poly_bound_growth_bound_predicates t S ⊔ nat_poly_bound_growth_bound_predicates φ (o.pow ι) = nat_poly_bound_growth_bound_predicates t (S ⊔ nat_poly_bound_growth_bound_predicates (φ - t) (o.pow ι))
  sup_power_mem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ nat_poly_bound_growth_bound_predicates φ (o.pow ι) ∈ L ι
  rel_pow_join_formula : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ nat_poly_bound_growth_bound_predicates φ (o.pow ι)) (T ⊔ nat_poly_bound_growth_bound_predicates φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ nat_poly_bound_growth_bound_predicates n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ nat_poly_bound_growth_bound_predicates n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (nat_poly_bound_growth_bound_predicates (-φ) (o.pow ι)) + rel (nat_poly_bound_growth_bound_predicates φ (o.pow ι)) A) atTop (𝓝 0)

namespace ring_like_structure_on_relation
variable (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Sub (ι : Type) := T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
abbrev X := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
def is_admissible_sub (S : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι) = T.nat_poly_bound_growth_bound_predicates t S
def rank_in_subset (S : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ := (T.rel S (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow ι))).toReal
def property_R_monotone_with_params (S S' : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : ℝ := (T.rel S S').toReal - (T.rel S' S).toReal
def holds_for_small_eta (φ : ℝ) (S : T.Sub ι) : T.Sub ι := S ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)
def cross_rel (S : T.Sub ι) (φ : ℝ) : ℝ := (T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι))).toReal
def is_supremum_in_C (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, S ≤ A) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, B ≤ A) → B ≤ S
def is_infimum_in_C (s : Set (T.Sub ι)) (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ (∀ A ∈ s, A ≤ S) ∧ ∀ B ∈ T.C ι, (∀ A ∈ s, A ≤ B) → S ≤ B
open Classical in
def sup_of_set_or_bot (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.is_supremum_in_C s S then h.choose else ⊥
open Classical in
def choose_largest_satisfying_sub (s : Set (T.Sub ι)) : T.Sub ι := if h : ∃ S, T.is_infimum_in_C s S then h.choose else ⊥
def theta_image_set (S : T.Sub ι) : T.Sub ι := T.choose_largest_satisfying_sub (Set.range fun t : ℝ≥0 => T.o.pow ι ⊓ T.nat_poly_bound_growth_bound_predicates (-t) S)
def scalar_map_padic_val_property (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) S
def scalar_map_trivial_property : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (q • (1 : Matrix ι ι ℤ)) S = S

end ring_like_structure_on_relation

end entropy_decomposition_determinant
