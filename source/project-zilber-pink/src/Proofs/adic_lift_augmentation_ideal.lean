import Proofs.adic_completeness_fixed_point

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
open MvPowerSeries almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion Matrix Ideal.Quotient
open Finsupp (degree single)

section
variable {P R B : Type} [CommRing P] [CommRing R] [CommRing B] {f : P →+* R} (e : f.Etale) {I : Ideal B} {g g' : R →+* B}
include e
theorem nilpotent_lift_uniqueness (n : IsNilpotent I) (a : g.comp f = g'.comp f) (h : ∀ r, g r - g' r ∈ I) : g = g' := by
  let := f.toAlgebra; let := (g.comp f).toAlgebra; have := e.toAlgebra
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext (R := P) I n (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (RingHom.congr_fun a r).symm⟩) fun r => Ideal.Quotient.eq.2 (h r))
theorem ring_hom_equality_mod_nilpotent {k : ℕ} (a : ((mk (I ^ k)).comp g).comp f = ((mk (I ^ k)).comp g').comp f) (h : ∀ r, g r - g' r ∈ I) (r : R) :
    g r - g' r ∈ I ^ k := Ideal.Quotient.eq.1 (RingHom.congr_fun (nilpotent_lift_uniqueness e (I := I.map (mk (I ^ k)))
  ⟨k, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩ a fun r =>
    (map_sub (mk (I ^ k)) (g r) (g' r) ▸ Ideal.mem_map_of_mem _ (h r) :)) r)
theorem adic_complete_lift_adic_lift_augmentation_ideal (c : IsAdicComplete I B) (j : P →+* B) (h : ((mk I).comp g).comp f = (mk I).comp j) :
    ∃ ψ : R →+* B, (∀ z, ψ (f z) = j z) ∧ ∀ r, ψ r - g r ∈ I := by
  let := f.toAlgebra; let := j.toAlgebra; have := e.toAlgebra
  obtain ⟨ψ, k⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := P) (I := I)
    ⟨(mk I).comp g, RingHom.congr_fun h⟩
  exact ⟨ψ, ψ.commutes, fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun k r)⟩
open TrivSqZeroExt in
theorem derivation_vanishes_on_ring {δ : R →+ B} (h : ∀ a b, δ (a * b) = g a * δ b + g b * δ a) (z : ∀ a, δ (f a) = 0) (r : R) : δ r = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : R →+* DualNumber B, ∀ r, y r = inl (g r) + inr (δ r) :=
    ⟨{ toFun r := inl (g r) + inr (δ r)
       map_one' := by simp [show δ 1 = 0 by simpa using h 1 1]
       map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp [h, mul_comm])
       map_zero' := by simp
       map_add' a b := TrivSqZeroExt.ext (by simp) (by simp) }, fun _ => rfl⟩
  simpa [hy] using congrArg (fun z : R →+* DualNumber B => (z r).snd) (nilpotent_lift_uniqueness e (g := y) (g' := (inlHom B B).comp g)
    (I := kerIdeal B B) ⟨2, kerIdeal_sq B B⟩ (RingHom.ext fun a => by simp [hy, z]) fun r => by simp [hy, kerIdeal])
end

def g_function_construction {B : Type} [CommRing B] (f : B →+ B) (h : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℤ B B :=
  .mk' f.toIntLinearMap h
abbrev diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (σ : Type) := MvPowerSeries σ ℂ
variable {σ τ ι : Type} [Fintype σ] [Fintype τ] {f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ} {k : ℕ}
theorem mem_power_series_ideal_iff_coeff : f ∈ irrelevant_ideal σ ℂ ^ k ↔ ∀ d, degree d < k → coeff d f = 0 := by
  have := mem_sub_pow ⊥ k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun d => ?_)
  rcases lt_or_ge (degree d) k with h | h
  · simp [h, Ideal.bot_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [Nat.sub_eq_zero_of_le h, h]
theorem image_membership_equiv : f ∈ irrelevant_ideal σ ℂ ↔ constantCoeff f = 0 := by
  rw [← pow_one (irrelevant_ideal σ ℂ), mem_power_series_ideal_iff_coeff]; simp [Finsupp.degree_eq_zero_iff]
theorem exists_compl_x : IsAdicComplete (irrelevant_ideal σ ℂ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) := by
  simpa using adic_complete_map_sup_monomial (σ := σ) (P := (⊥ : Ideal ℂ)) inferInstance
def euler_operator (σ : Type) [Fintype σ] : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) := ∑ i, (X i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • pderiv i
theorem euler_operator_apply (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : euler_operator σ f = ∑ i, X i * pderiv i f :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (M := diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) _ _) f).trans (Finset.sum_apply _ _ _)
theorem euler_operator_coeff (d : σ →₀ ℕ) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : coeff d (euler_operator σ f) = degree d * coeff d f := by
  rw [euler_operator_apply, map_sum, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := exists_add_of_le h
    rw [one_mul, add_tsub_cancel_left, coeff_pderiv, add_comm e, mul_comm]; simp [add_comm]
  · rw [show d i = 0 by simpa using h, Nat.cast_zero, zero_mul]
theorem nat_coeff_mul_coeff (d : σ →₀ ℕ) (c : ℕ) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : coeff d ((c : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) * f) = c * coeff d f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
theorem euler_operator_maps_to_augmentation_ideal (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : euler_operator σ f ∈ irrelevant_ideal σ ℂ := euler_operator_apply f ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (col_elem_in_span i)
theorem euler_operator_ideal_shift (h : f ∈ irrelevant_ideal σ ℂ ^ k) : euler_operator σ f - k * f ∈ irrelevant_ideal σ ℂ ^ (k + 1) := mem_power_series_ideal_iff_coeff.2 fun d l => by
  rw [map_sub, euler_operator_coeff, nat_coeff_mul_coeff]
  rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
  exacts [by rw [l, sub_self], by rw [mem_power_series_ideal_iff_coeff.1 h d l, mul_zero, mul_zero, sub_self]]
theorem euler_operator_ideal_descent {c : ℕ} (z : c = 0 → f ∈ irrelevant_ideal σ ℂ) (h : euler_operator σ f + c * f ∈ irrelevant_ideal σ ℂ ^ k) : f ∈ irrelevant_ideal σ ℂ ^ k := mem_power_series_ideal_iff_coeff.2 fun d l => by
  have := mem_power_series_ideal_iff_coeff.1 h d l
  rw [map_add, euler_operator_coeff, nat_coeff_mul_coeff, ← add_mul, ← Nat.cast_add, mul_eq_zero, Nat.cast_eq_zero, add_eq_zero,
    Finsupp.degree_eq_zero_iff] at this
  exact this.elim (fun ⟨a, b⟩ => a ▸ image_membership_equiv.1 (z b)) id
theorem euler_partial_derivative_commute (i : σ) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : pderiv i (euler_operator σ f) = euler_operator σ (pderiv i f) + pderiv i f := MvPowerSeries.ext fun d => by
  simp only [map_add, coeff_pderiv, euler_operator_coeff, Finsupp.degree_single]; push_cast; ring

section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω Y : Matrix n n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)}
omit [Fintype σ] [DecidableEq n] in
theorem derivation_matrix_product_levi (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) (M N : Matrix n n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)) : (M * N).map δ = M.map δ * N + M * N.map δ :=
  Matrix.ext fun i j => by simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
omit [DecidableEq n] in
theorem euler_ode_trivial_solution (o : ∀ i j, Ω i j ∈ irrelevant_ideal σ ℂ) {c : ℕ} (z : c = 0 → Y.map constantCoeff = 0) (h : Y.map (euler_operator σ) + c • Y = Ω * Y) :
    Y = 0 := Matrix.ext fun i j => krull_intersection_zero exists_compl_x fun k => by
  induction k generalizing i j with
  | zero => simp
  | succ k ih => exact euler_operator_ideal_descent (c := c) (fun e => image_membership_equiv.2 (congrFun₂ (z e) i j)) (by
      rw [← nsmul_eq_mul, show euler_operator σ (Y i j) + c • Y i j = _ from congrFun₂ h i j]
      exact sum_mem fun l _ => ideal_mul_power_increments (o i l) (ih l j))
theorem exp_conjugation_linear_map (o : ∀ i j, Ω i j ∈ irrelevant_ideal σ ℂ) : ∃ Y : Matrix n n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ), Y.map constantCoeff = 1 ∧ Y.map (euler_operator σ) = Ω * Y := by
  choose S s using fun f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ => mv_power_series_coefficient_surjection fun d => coeff d f / degree d
  obtain ⟨u, e⟩ := adic_contractive_fixed_point exists_compl_x (fun (u : n × n → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) q => C ((1 : Matrix n n ℂ) q.1 q.2) + S (∑ l, Ω q.1 l * u (l, q.2)))
    fun k u v h q => mem_power_series_ideal_iff_coeff.2 fun d l => by
      rw [add_sub_add_left_eq_sub, map_sub, s, s, ← sub_div, ← map_sub, ← Finset.sum_sub_distrib,
        mem_power_series_ideal_iff_coeff.1 (sum_mem fun l _ => mul_sub (Ω q.1 l) _ _ ▸ ideal_mul_power_increments (o _ l) (h _)) d l, zero_div]
  refine ⟨of fun i j => u (i, j), Matrix.ext fun i j => ?_, Matrix.ext fun i j => MvPowerSeries.ext fun d => ?_⟩
  · rw [map_apply, of_apply, ← congrFun e (i, j), map_add, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, s]; simp
  · rw [map_apply, of_apply, ← congrFun e (i, j), map_add, show euler_operator σ (C _) = 0 from (euler_operator σ).map_algebraMap _, zero_add, euler_operator_coeff, s]
    obtain rfl | n := eq_or_ne d 0
    · rw [map_zero, Nat.cast_zero, zero_mul]
      exact (image_membership_equiv.1 (sum_mem fun l _ => Ideal.mul_mem_right _ _ (o i l))).symm
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 n))
theorem flat {A : σ → Matrix n n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ)} (h : ∀ i j, (A j).map (pderiv i) - (A i).map (pderiv j) = A i * A j - A j * A i) :
    ∃ Y : Matrix n n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ), Y.map constantCoeff = 1 ∧ ∀ i, Y.map (pderiv i) = A i * Y := by
  classical
  have o : ∀ i j, (∑ l, (X l : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • A l) i j ∈ irrelevant_ideal σ ℂ := fun i j => by
    rw [Matrix.sum_apply]; exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (col_elem_in_span l)
  obtain ⟨Y, y, e⟩ := exp_conjugation_linear_map o
  refine ⟨Y, y, fun i => sub_eq_zero.1 (euler_ode_trivial_solution o (c := 1) (fun z => absurd z one_ne_zero) ?_)⟩
  have a : (Y.map (euler_operator σ)).map (pderiv i) = (Y.map (pderiv i)).map (euler_operator σ) + Y.map (pderiv i) := Matrix.ext fun _ _ => euler_partial_derivative_commute i _
  have b : (∑ l, (X l : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • A l).map (pderiv i) - (A i).map (euler_operator σ) =
      A i + (A i * ∑ l, (X l : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • A l - (∑ l, (X l : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) • A l) * A i) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, ← h]
    ext1 p q
    simp [Matrix.sum_apply, euler_operator_apply, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, mul_sub]
    ring
  rw [e, derivation_matrix_product_levi] at a
  rw [Matrix.map_sub _ (map_sub _), derivation_matrix_product_levi, e, one_smul]
  linear_combination (norm := noncomm_ring) b * Y - a
end

def commutes_with_ad (η : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ) : Prop := (∀ c, η (C c) = C c) ∧ ∀ f, constantCoeff (η f) = constantCoeff f
theorem exists_hom_from_vanishing_data {b : σ → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ} (h : ∀ i, constantCoeff (b i) = 0) : ∃ η, commutes_with_ad η ∧ ∀ i, η (X i) = b i := by
  obtain ⟨η, c, e⟩ := flat_relation_exists exists_compl_x C b fun i => image_membership_equiv.2 (h i)
  exact ⟨η, ⟨c, RingHom.congr_fun (adic_complete_ring_hom_unique (I := ⊥) (f := constantCoeff.comp η) inferInstance (by simp [e, h]) (by simp [c])
    (by simp [e, h]))⟩, e⟩
variable {η : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ}
theorem commutes_with_ad.pow (h : commutes_with_ad η) (m : f ∈ irrelevant_ideal σ ℂ ^ k) : η f ∈ irrelevant_ideal τ ℂ ^ k :=
  ring_hom_preserves_ideal_power (f := η) (I' := irrelevant_ideal τ ℂ) (fun g a => image_membership_equiv.2 ((h.2 g).trans (image_membership_equiv.1 a))) m
theorem commutes_with_ad.error_bound_for_injective_evaluation (h : commutes_with_ad η) (δ : Derivation ℂ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ)) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : δ (η f) = ∑ i, δ (η (X i)) * η (pderiv i f) :=
  filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion.error_bound_for_injective_evaluation exists_compl_x η (fun i => image_membership_equiv.2 ((h.2 _).trans (constantCoeff_X i))) (g_function_construction δ.toLinearMap.toAddMonoidHom δ.leibniz)
    (fun c => (congrArg δ (h.1 c)).trans (δ.map_algebraMap c)) f
abbrev linear_combination_of_evaluations (G : ι → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : Matrix ι σ ℂ := of fun a k => coeff (single k 1) (G a)
omit [Fintype σ] in
theorem constant_coeff_pderiv_eq_linear_coeff (i : σ) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : constantCoeff (pderiv i f) = coeff (single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
theorem commutes_with_ad.linear_combination_of_evaluations (h : commutes_with_ad η) (G : ι → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) : linear_combination_of_evaluations (η ∘ G) = linear_combination_of_evaluations G * linear_combination_of_evaluations (η ∘ X) := Matrix.ext fun a k => by
  simpa [constant_coeff_pderiv_eq_linear_coeff, h.2, mul_comm, mul_apply] using congrArg constantCoeff (h.error_bound_for_injective_evaluation (pderiv k) (G a))
theorem frobenius_map_X [DecidableEq σ] : linear_combination_of_evaluations (X : σ → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ) = 1 := Matrix.ext fun a k => by
  simp [← constant_coeff_pderiv_eq_linear_coeff, pderiv_X, Pi.single_apply, one_apply, apply_ite constantCoeff]
theorem action_preserves_membership {G : σ → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ} (h : ∀ i, constantCoeff (G i) = 0) (u : Function.Injective (linear_combination_of_evaluations G).mulVec) :
    ∃ φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ, commutes_with_ad φ ∧ Function.Injective φ ∧ ∀ i, φ (G i) = X i := by
  classical
  obtain ⟨η, l, e⟩ := exists_hom_from_vanishing_data h
  have c := exists_compl_x (σ := σ)
  have j : (irrelevant_ideal σ ℂ).map η = irrelevant_ideal σ ℂ := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun g a => image_membership_equiv.2 ((l.2 g).trans (image_membership_equiv.1 a)))
      (Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range _))
        (IsAdicComplete.le_jacobson_bot (irrelevant_ideal σ ℂ)) (Ideal.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, q⟩ := (mulVec_injective_iff_isUnit.1 u).exists_left_inv
    refine Submodule.mem_sup.2 ⟨∑ a, C (Q i a) * G a, sum_mem fun a _ => Ideal.mul_mem_left _ _
      (e a ▸ Ideal.mem_map_of_mem _ (col_elem_in_span a)), _, ?_, add_sub_cancel _ _⟩
    rw [Ideal.smul_eq_mul, ← sq]
    refine mem_power_series_ideal_iff_coeff.2 fun d l => ?_
    rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
    · obtain ⟨k, rfl⟩ := (Finsupp.range_single_one (σ := σ)).ge l
      rw [map_sub, show coeff _ _ = _ from congrFun₂ (frobenius_map_X.trans q.symm) i k]
      simp [mul_apply]
    · rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 l)]; simp [h]
  have s : Function.Surjective η := surjective_of_mk_map_comp_surjective (I := irrelevant_ideal σ ℂ) η (haus := j.symm ▸ c.toIsHausdorff) fun y => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    exact ⟨C (constantCoeff y), Ideal.Quotient.eq.2 (j.symm ▸ image_membership_equiv.2 (by simp [l.2]))⟩
  obtain ⟨n, st⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherianRing (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ))
    ⟨fun n => RingHom.ker (η ^ n), monotone_nat_of_le_succ fun n x a => by
      rw [RingHom.mem_ker] at a ⊢; rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, a, map_zero]⟩
  let φ := RingEquiv.ofBijective η ⟨(injective_iff_map_eq_zero η).2 fun x z => by
    obtain ⟨y, rfl⟩ := (RingHom.coe_pow η n ▸ s.iterate n : Function.Surjective (η ^ n)) x
    exact (st (n + 1) n.le_succ).ge (show (η ^ (n + 1)) y = 0 by rw [pow_succ']; exact z), s⟩
  exact ⟨φ.symm, ⟨fun c => φ.symm_apply_eq.2 (l.1 c).symm, fun f => (l.2 _).symm.trans (congrArg _ (φ.apply_symm_apply f))⟩,
    φ.symm.injective, fun i => φ.symm_apply_eq.2 (e i).symm⟩
omit [Fintype σ] [Fintype τ] in
theorem commutes_with_ad.comp {ρ : Type} {η' : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds τ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds ρ} (h' : commutes_with_ad η') (h : commutes_with_ad η) : commutes_with_ad (η'.comp η) :=
  ⟨fun c => (congrArg η' (h.1 c)).trans (h'.1 c), fun f => (h'.2 _).trans (h.2 f)⟩
def alternating_bilinear_trace_nondegenerate (v : σ → ℂ) (η : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Unit) : Prop := commutes_with_ad η ∧ ∀ i, η (X i) = X () * C (v i)
theorem exists_shift_hom (v : σ → ℂ) : ∃ η, alternating_bilinear_trace_nondegenerate v η := exists_hom_from_vanishing_data (by simp)
theorem alternating_bilinear_trace_nondegenerate.iterate_R_ge_two {v : σ → ℂ} {η} (h : alternating_bilinear_trace_nondegenerate v η) {G : ι → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds σ} (z : linear_combination_of_evaluations G *ᵥ v = 0) (a : ι) :
    η (G a) - C (constantCoeff (G a)) ∈ irrelevant_ideal Unit ℂ ^ 2 := mem_power_series_ideal_iff_coeff.2 fun d l => by
  rcases (Nat.lt_succ_iff.1 l).eq_or_lt with l | l
  · obtain ⟨k, rfl⟩ := (Finsupp.range_single_one (σ := Unit)).ge l
    change coeff (single k 1) _ = _
    rw [map_sub, show coeff _ (η (G a)) = _ from congrFun₂ (h.1.linear_combination_of_evaluations G) a k, ← constant_coeff_pderiv_eq_linear_coeff, pderiv_C, map_zero, sub_zero]
    simpa [mul_apply, h.2, mulVec, dotProduct, coeff_X] using congrFun z a
  · rw [(Finsupp.degree_eq_zero_iff d).1 (Nat.lt_one_iff.1 l)]; simp [h.1.2]
theorem unit_ideal_coeff_vanishing {c : ℂ} (h : X () ^ k * C c ∈ irrelevant_ideal Unit ℂ ^ (k + 1)) : c = 0 := by
  simpa [coeff_X_pow] using mem_power_series_ideal_iff_coeff.1 h (single () k) (by simp)
theorem tensor_balance_indicator_extended (h : ∀ v η, alternating_bilinear_trace_nondegenerate v η → η f = 0) : f = 0 := krull_intersection_zero exists_compl_x fun k => by
  induction k with
  | zero => simp
  | succ k ih =>
    have t : f - truncTotal (k + 1) f ∈ irrelevant_ideal σ ℂ ^ (k + 1) := mem_power_series_ideal_iff_coeff.2 fun d l => by simp [coeff_truncTotal f l]
    suffices z : truncTotal (k + 1) f = 0 by simpa [z] using t
    refine MvPolynomial.funext fun v => ?_
    obtain ⟨η, l⟩ := exists_shift_hom v
    have := l.1.pow t
    rw [map_sub, h v η l, zero_sub, neg_mem_iff, show η (truncTotal (k + 1) f) = _ from RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := η.comp MvPolynomial.coeToMvPowerSeries.ringHom) (g := MvPolynomial.eval₂Hom C fun i => X () * C (v i))
      (by simp [l.1.1]) (by simp [l.2])) (truncTotal (k + 1) f)] at this
    refine unit_ideal_coeff_vanishing (k := k) ((congrArg (· ∈ _) ?_).mp this)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d m => ?_
    have l : degree d < k + 1 := not_le.1 fun l => MvPolynomial.mem_support_iff.1 m (coeff_truncTotal_eq_zero f l)
    rw [← (Nat.lt_succ_iff.1 l).eq_or_lt.resolve_right fun o =>
      MvPolynomial.mem_support_iff.1 m ((coeff_truncTotal f l).trans (mem_power_series_ideal_iff_coeff.1 ih d o))]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_left_comm]
theorem row_at_label {d : ℕ} {M : Matrix ι (Fin d) ℂ} [Fintype ι] (h : Function.Injective M.mulVec) :
    ∃ I : Fin d → ι, Function.Injective (M.submatrix I id).mulVec := by
  obtain ⟨κ, a, i, s, l⟩ := exists_linearIndependent' ℂ M.row
  have := Fintype.ofInjective a i
  have c : Fintype.card κ = d := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 l, Set.finrank, s, ← rank_eq_finrank_span_row, rank,
      LinearMap.finrank_range_of_inj h, Module.finrank_fin_fun]
  exact ⟨a ∘ (Fintype.equivFinOfCardEq c).symm, mulVec_injective_iff_isUnit.2
    (linearIndependent_rows_iff_isUnit.1 (l.comp _ (Equiv.injective _)))⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.M
