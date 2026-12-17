import Proofs.witt_filtration_bounds
import Auxiliary.witt_vector_teichmuller

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem witt_vector_coefficient_in_filter.witt_vector_shifted_index_bound (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem witt_vector_coefficient_in_filter.mono (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a) (h : γ ≤ δ) :
    witt_vector_coefficient_in_filter p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem witt_vector_coefficient_in_filter.zero_2 : witt_vector_coefficient_in_filter p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem witt_vector_coefficient_in_filter.add (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a) (hb : witt_vector_coefficient_in_filter p Φ α γ m b) :
    witt_vector_coefficient_in_filter p Φ α γ m (a + b) :=
  fun j hj => (coeff_in_filter_scaled.add (ha.witt_vector_shifted_index_bound hΦ hj) (hb.witt_vector_shifted_index_bound hΦ hj)) j le_rfl

theorem witt_vector_coefficient_in_filter.tag_negate (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a) : witt_vector_coefficient_in_filter p Φ α γ m (-a) :=
  fun j hj => (coeff_in_filter_scaled.tag_negate (ha.witt_vector_shifted_index_bound hΦ hj)) j le_rfl

theorem witt_vector_coefficient_in_filter.finsum_x (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, witt_vector_coefficient_in_filter p Φ α γ m (c i)) : witt_vector_coefficient_in_filter p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact witt_vector_coefficient_in_filter.zero_2
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem witt_vector_coefficient_in_filter.witt_vector_predicate_from_weaker (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) : witt_vector_coefficient_in_filter p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem witt_vector_coefficient_in_filter.witt_vector_bound_shift_down (hΦ : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) (h0 : a.coeff 0 = 0) :
    witt_vector_coefficient_in_filter p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem witt_vector_coefficient_in_filter.witt_vector_iterated_verschiebung {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    witt_vector_coefficient_in_filter p Φ α γ m (witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i x) := by
  intro j _
  rw [witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung_coeff]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem witt_vector_coefficient_in_filter.congr (ha : witt_vector_coefficient_in_filter p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : witt_vector_coefficient_in_filter p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem witt_vector_coefficient_in_filter.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a)
    (hb : witt_vector_coefficient_in_filter p Φ α δ m b) :
    witt_vector_coefficient_in_filter p Φ α (γ + δ) m (a * b) := by
  refine witt_vector_coefficient_in_filter.congr (a := (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine witt_vector_coefficient_in_filter.finsum_x hΦ fun i hi => witt_vector_coefficient_in_filter.finsum_x hΦ fun l hl => ?_
    rw [witt_verschiebung_teichmuller.teichmuller_mul_commute]
    apply witt_vector_coefficient_in_filter.witt_vector_iterated_verschiebung
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum]

def witt_filtration_subgroup (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | witt_vector_coefficient_in_filter p Φ α γ m a}
  add_mem' ha hb := witt_vector_coefficient_in_filter.add hΦ ha hb
  zero_mem' := witt_vector_coefficient_in_filter.zero_2
  neg_mem' ha := witt_vector_coefficient_in_filter.tag_negate hΦ ha

def witt_filtration_filter [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F γ := witt_filtration_subgroup hΦ α γ m
  one := by
    show witt_vector_coefficient_in_filter p Φ α 0 m 1
    exact witt_vector_coefficient_in_filter.witt_vector_predicate_from_weaker hΦ coeff_in_filter_scaled.one_2
  mul {x y u v} hu boolean_component_weight := by
    show witt_vector_coefficient_in_filter p Φ α (x + y) m (u * v)
    exact witt_vector_coefficient_in_filter.mul hΦ hu boolean_component_weight

theorem witt_coeff_add_correction (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set product_le_exponential := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [if_then_pick]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + product_le_exponential)) := by
    have idempotent_commutes_with_a : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have matrix_dim : WittVector.select P b + product_le_exponential = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -idempotent_commutes_with_a - matrix_dim
  have hab := matroid_isomorphism.witt_vector_add_coeff_below (hi a) (hi b)
  have hcab := matroid_isomorphism.witt_vector_add_coeff_below (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [if_then_pick]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [if_then_pick]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [if_then_pick]; simp [P]
    have h3 : product_le_exponential.coeff j = b.coeff j := by rw [if_then_pick]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [if_then_pick]
      simp [P, hl]

omit [Fact p.Prime] in
theorem witt_vector_coefficient_in_filter.witt_truncation_valuation (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have if_then_pick : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [if_then_pick]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem witt_vector_coefficient_in_filter.witt_vector_predicate_add_coeff (hΦ : Monotone Φ.F) (ha : witt_vector_coefficient_in_filter p Φ α γ m a)
    (hb : witt_vector_coefficient_in_filter p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_coeff_add_correction]
  exact (coeff_in_filter_scaled.add (ha.witt_truncation_valuation hΦ hj) (hb.witt_truncation_valuation hΦ hj)) j le_rfl

theorem witt_vector_coefficient_in_filter.witt_finsum_coeff_in_ideal (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, witt_vector_coefficient_in_filter p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, witt_vector_coefficient_in_filter p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (witt_vector_coefficient_in_filter.witt_vector_predicate_add_coeff hΦ (h i (Finset.mem_insert_self _ _)) (witt_vector_coefficient_in_filter.finsum_x hΦ hmem) hj)
      (ih hmem)

end bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_vector_main_result_3 : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.bounded_pole_structure.witt_filtration_transfer_statement p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨witt_filtration_filter hΦ α m, fun γ δ h a ha => witt_vector_coefficient_in_filter.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨witt_vector_coefficient_in_filter.witt_vector_predicate_from_weaker hΦ ha, fun h0 => witt_vector_coefficient_in_filter.witt_vector_bound_shift_down hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => witt_vector_coefficient_in_filter.witt_finsum_coeff_in_ideal hΦ t c hc hjm⟩

end

end

section

noncomputable section

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure

namespace witt_vector_frobenius

open MvPolynomial valuation_weight_filtration

section h_section_4

def recursive_step_def {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then recursive_step_def step k else 0) j
termination_by j

theorem recursive_step_unfold_witt_vector_frobenius_3 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (reduce_polynomial_identity_to_S : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    recursive_step_def step j = step (recursive_step_def step) j := by
  rw [recursive_step_def]
  exact reduce_polynomial_identity_to_S _ _ _ fun k hk => by simp [hk]

end h_section_4

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem partial_derivative_preserves_total_degree {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem truncate_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (matroid_isomorphism.sqrt_eight_lambda_eta j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {y : R} {ξ : Fin s → R}

end Witt

end witt_vector_frobenius

end bounded_height_framework.height_bound_implications.bounded_pole_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.finsupp_weight_filtration
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure

section Weight
variable {p : ℕ}

theorem weight_eq_sum_2 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem finsupp_weight_monotone_in_weight {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [weight_eq_sum_2, weight_eq_sum_2]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem slice_weight_le_total_weight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : weight_exponent p i v ≤ degree_weight_witt_verschiebung_filtration p v := by
  unfold weight_exponent degree_weight_witt_verschiebung_filtration
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem finsupp_coeff_le_weight_finsupp_weight_filtration {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
  have boolean_component_weight : 0 < degree_weight_witt_verschiebung_filtration p v := by
    unfold degree_weight_witt_verschiebung_filtration
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum_2]
  calc b v ≤ b v * degree_weight_witt_verschiebung_filtration p v := Nat.le_mul_of_pos_right _ boolean_component_weight
    _ ≤ ∑ u, b u * degree_weight_witt_verschiebung_filtration p u :=
      Finset.single_le_sum (f := fun u => b u * degree_weight_witt_verschiebung_filtration p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem bounded_weight_finsupp_finite_partition_series_bounds (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((finsupp_coeff_le_weight_finsupp_weight_filtration b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {B : Type} [DecidableEq B] (𝒯 : tree_data_witt_verschiebung_filtration_3 p K Φ g B)
  (η : B → Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (N : ℕ)

end Frames

section variable_index_type_monic_factorization_degree_bounds
variable {s m : ℕ}

variable (K : Type) [Field K]

end variable_index_type_monic_factorization_degree_bounds

section Arithmetic

end Arithmetic

end bounded_height_framework.height_bound_implications.bounded_pole_structure.finsupp_weight_filtration

end

end

section

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem finite_rank_bound_via_kernels_and_submodules {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have h_psi_prop_2 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih h_psi_prop_2
    have opaque_X_property_from_group_data : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact opaque_X_property_from_group_data u u.2
    have existence_of_differentiable_determinant_function : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← existence_of_differentiable_determinant_function, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem filtered_module_nonzero_element_for_every_field : ∀ (K : Type) [Field K], filtered_module_rank_bound K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finite_rank_bound_via_kernels_and_submodules st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, kernel_nonzero⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => kernel_nonzero (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end bounded_height_framework.height_bound_implications.bounded_pole_structure

end
