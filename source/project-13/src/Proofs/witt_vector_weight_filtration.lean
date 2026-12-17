import Proofs.hensel_lift_witt_vectors
import Proofs.witt_vector_evaluation
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist
import Auxiliary.mv_poly_weight_bounds

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

namespace weight_filtration

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s)

end Tower

section Weight
variable (p : ℕ)

def witt_p_weight {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) : ℤ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => (p : ℤ) ^ v.1.2) a

theorem weight_additive_witt_vector_weighted_filtration {ι : Type} {dep : ι → ℕ} (a b : grid_index_type dep) :
    witt_p_weight p (a + b) = witt_p_weight p a + witt_p_weight p b := map_add _ _ _

theorem weight_zero_witt_vector_weighted_filtration {ι : Type} {dep : ι → ℕ} : witt_p_weight p (0 : grid_index_type dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem times_p_eq_weight {ι : Type} (n : ℕ) (a : grid_index_type fun _ : ι => n) :
    degree_2 p 1 a * (p : ℝ) ^ n = p * (witt_p_weight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [degree_2, witt_p_weight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, monomial_weight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem valuation_le_iff_scaled_le {ι : Type} {n : ℕ} (hn : 0 < n) (a : grid_index_type fun _ : ι => n) (k : ℝ) :
    degree_2 p 1 a ≤ k ↔ (witt_p_weight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := times_p_eq_weight p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (witt_p_weight p a : ℝ) = degree_2 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def filtered_subgroup_witt_vector_weighted_filtration (x : ℤ) : AddSubgroup (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * degree_2 p 1 J) ∧
    (x < witt_p_weight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem constant_in_filtered_subgroup {h : computable_with_exp_bound K fun _ : Φ => n} (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · rw [coeff_C]
    split_ifs with ha
    · subst left_kernel_of_one_minus_eps ha
      refine ⟨by simpa [degree_2] using hh, fun h => ?_⟩
      rw [weight_zero_witt_vector_weighted_filtration] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mapped_polynomial_in_filtered_class {P : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * degree_2 p 1 J)) :
    (MvPolynomial.map C P : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [weight_zero_witt_vector_weighted_filtration]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem constant_variable_in_filtered_class (v : tree_node_tree_pullback_submodule fun _ : ι => n) :
    (C (X v) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [degree_2] using C_mem p (1 : K),
        fun h => absurd h (by subst ha; simp [witt_p_weight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def filtration_is_ring_filter : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := filtered_subgroup_witt_vector_weighted_filtration p n N
  one := by simpa using constant_in_filtered_subgroup (ι := ι) (κ := κ) (N := N) (C_mem p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have left_kernel_of_one_minus_eps := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← weighted_sum_additive_in_finsupp, left_kernel_of_one_minus_eps] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, weight_additive_witt_vector_weighted_filtration] at h
      rcases lt_or_ge x (witt_p_weight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem filtration_monotone_witt_vector_weighted_filtration : Monotone (filtration_is_ring_filter (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebra_map_in_filtration_zero_weight_filtration (c : K) :
    algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (filtration_is_ring_filter p n N).F 0 := by
  have : algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact constant_in_filtered_subgroup (C_mem p c) le_rfl

theorem pow_mem_f_zero {S : Type} [CommRing S] (Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (κ : combinatorial_data_structure Φ B s) (n : ℕ)

end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : auxiliary_structure_system_frame γ s Φ B) (κ : combinatorial_data_structure Φ B s)

end Clear

end weight_filtration
end bounded_height_framework.V.graded_valuation_witt_vectors

end

end

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)

namespace witt_vector_truncation
open weight_filtration

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)

theorem solution_preserved_under_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : unit_solution_condition 𝓜 c T Θ v) :
    unit_solution_condition 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, eval_split_vars_hom (fun g => f (c g)) (fun i => f (T i)) P = f (eval_split_vars_hom c T P) := fun P => by
    rw [eval_split_vars_hom, eval_split_vars_hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, poly_eval_via_split_hom (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (poly_eval_via_split_hom c T Θ a) :=
      fun a => by
    rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem ring_hom_preserves_ideal_condition {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c) : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem eval_of_map_eq_algebra_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (teichm_ller_lift p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_coeff_at_X, variable_filtration_witt_coefficient.witt_polynomial_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_constant {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : tree_lift_data p ι S)
    (Q : computable_with_exp_bound K dep) : ev K dep (tree_lift_data.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_commute (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncation_ideal_witt_vector_truncation_3 : Ideal (computable_with_exp_bound S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ degree_2 p 1 J})

abbrev truncated_mv_polynomial_ring : Type := computable_with_exp_bound S (fun _ : Fin s => n) ⧸ truncation_ideal_witt_vector_truncation_3 p S s n t

def truncated_witt_vector : tree_lift_data p (Fin s) (truncated_mv_polynomial_ring p S s n t) := tree_lift_data.map (Ideal.Quotient.mk _) (teichm_ller_lift p _ S)

def witt_vector_algebra_map_kappa_filtration_witt : WittVector p S →+* WittVector p (truncated_mv_polynomial_ring p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem eval_of_eq_quotient_mk {K : Type} [CommRing K] [Algebra K S] (Q : computable_with_exp_bound K fun _ : Fin s => n) :
    ev K _ (truncated_witt_vector p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← eval_of_map_eq_algebra_map p]
  exact (ev_map_commute (Ideal.Quotient.mkₐ K (truncation_ideal_witt_vector_truncation_3 p S s n t)) (teichm_ller_lift p _ S) Q).symm

theorem quotient_mk_C_eq_algebra_map_witt_vector_truncation_2 (x : S) : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) (C x) =
    algebraMap S (truncated_mv_polynomial_ring p S s n t) x := rfl

theorem coeff_agreement_under_quotient {P P' : computable_with_exp_bound S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncation_ideal_witt_vector_truncation_3 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : grid_index_type fun _ : Fin s => n}
    (left_kernel_of_one_minus_eps : degree_2 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncation_ideal_witt_vector_truncation_3, mem_ideal_span_monomial_image] at h
  by_contra kernel_nonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 kernel_nonzero)
  have : degree_2 p 1 J' ≤ degree_2 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, weighted_sum_additive_in_finsupp]
    exact le_add_of_nonneg_right (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ degree_2 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : combinatorial_data_structure Φ B s)

def witt_vector_exponential_map {A : Type} [CommRing A] [Algebra K A]
    (ρ : tree_lift_data p Φ (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : Fin s => n))
    (w : tree_lift_data p Φ A) (ε : tree_lift_data p (Fin s) A) : tree_lift_data p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end witt_vector_truncation

end bounded_height_framework.V.graded_valuation_witt_vectors

end

end
