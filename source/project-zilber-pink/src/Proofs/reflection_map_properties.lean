import Proofs.unit_separated_ring
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : lie_algebra_basis_structure l}

abbrev commutant_of_J (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def zeta_norm_bounds (v ν : Fin l → ℤ) : commutant_of_J l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem reflection_map_apply_x (v ν w : Fin l → ℤ) : zeta_norm_bounds v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem reduce_dot_product (v ν w μ : Fin l → ℤ) : zeta_norm_bounds v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [reflection_map_apply_x, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem weight_pair_condition.threshold_count (c : weight_pair_condition H i j m ν) (w) : zeta_norm_bounds (H.wt i) ν (zeta_norm_bounds (H.wt i) ν w) = w := by
  rw [reflection_map_apply_x _ _ (zeta_norm_bounds _ _ _), reduce_dot_product, c.two, reflection_map_apply_x]; module
theorem weight_pair_condition.reflection_composition_identity (c : weight_pair_condition H i j m ν) : zeta_norm_bounds (H.wt i) ν * zeta_norm_bounds (H.wt i) ν = 1 := LinearMap.ext c.threshold_count
theorem weight_pair_condition.reflection_fixes_v (c : weight_pair_condition H i j m ν) : zeta_norm_bounds (H.wt i) ν (H.wt i) = -H.wt i := by rw [reflection_map_apply_x, c.two]; module
theorem weight_pair_condition.symm (c : weight_pair_condition H i j m ν) : weight_pair_condition H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.weight_inverse_exists, c.ne, by rw [dotProduct_neg, c.delta_eq_difference, neg_neg], by
    rw [← neg_sub, smul_neg, c.commutator_x, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.extract_witness_from_existential_bounded_field_degree_framework a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.neg_2, Pi.neg_apply]⟩
theorem weight_pair_condition.real_span_lie (c : weight_pair_condition H i j m ν) : zeta_norm_bounds (H.wt j) (-ν) = zeta_norm_bounds (H.wt i) ν := LinearMap.ext fun w => by
  rw [reflection_map_apply_x, reflection_map_apply_x, c.neg_2, dotProduct_neg, neg_smul_neg]
theorem weight_range_membership {M : sq_matrix n R} (h : M ∈ approx_condition_A H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def transcendence_setup_transcendence_approximation_main (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def irreducible_weight_def (v : Fin l → ℤ) : Prop := transcendence_setup_transcendence_approximation_main H ρ Λ v ∧ ∀ a b, transcendence_setup_transcendence_approximation_main H ρ Λ a → transcendence_setup_transcendence_approximation_main H ρ Λ b → v ≠ a + b
variable (H) in
def elementary_transform_set (p : (Fin l → ℤ) → Prop) : Set (commutant_of_J l) := {ω | ∃ i j m ν, weight_pair_condition H i j m ν ∧ p (H.wt i) ∧ ω = zeta_norm_bounds (H.wt i) ν}
variable (H Λ) in
def transform_submonoid : Submonoid (commutant_of_J l) := .closure (elementary_transform_set H (· ∈ Λ))
theorem generator_membership (c : weight_pair_condition H i j m ν) (h : H.wt i ∈ Λ) : zeta_norm_bounds (H.wt i) ν ∈ transform_submonoid H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem submonoid_le_normalizer : transform_submonoid H Λ ≤ matrix_inverse_pair (transform_submonoid H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, generator_membership c h, c.reflection_composition_identity, c.reflection_composition_identity⟩)
theorem transcendence_setup_transcendence_approximation_main.no_opposite_pair (h : transcendence_setup_transcendence_approximation_main H ρ Λ v) (h' : transcendence_setup_transcendence_approximation_main H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem transcendence_setup_transcendence_approximation_main.spectrum_ncard (h : transcendence_setup_transcendence_approximation_main H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem minimal_induction {p : (Fin l → ℤ) → Prop} (h : ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → (∀ w, transcendence_setup_transcendence_approximation_main H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v boolean_component_weight fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem span_membership_set (h : ∀ a, irreducible_weight_def H ρ Λ a → a ⬝ᵥ ν ≤ 0) (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  minimal_induction (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) boolean_component_weight

variable (σ : Std H) {ω : commutant_of_J l}
include σ
theorem Std.sl2_weight_integer (c : weight_pair_condition H i j m ν) (boolean_component_weight : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ zeta_norm_bounds (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := boolean_component_weight
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := single_in_weight_submodule_algebraic_group_decomposition (H := H) (R := ℝ) (ν := ν) b
  have bound_iterated := c.commutator_span σ.std_implies_real_structure (μ := m / 2) (by ring) s
  have k_leq_R_bound := c.commutator_span σ.std_implies_real_structure (μ := m / 2) (by ring) (weight_submodule_ad_shift s c.delta_eq_difference)
  rw [c.z (weight_submodule_ad_shift s c.two) (by omega), mulVec_zero, zero_add] at bound_iterated
  have e := ad_single_in_weight_support (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at bound_iterated
    simpa [m0, h.ne'] using congrFun bound_iterated b
  have shift_two := weight_range_membership e n1
  rw [c.neg_2, ← sub_eq_add_neg] at shift_two
  refine ⟨shift_two, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.extract_witness_from_existential_bounded_field_degree_framework b; omega
  · rwa [reflection_map_apply_x, f, one_smul]
  · rw [reflection_map_apply_x, f, two_smul, sub_eq_add_neg, neg_add, ← c.neg_2]
    refine weight_range_membership (weight_support_mul e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [bound_iterated, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at k_leq_R_bound
    exact k_leq_R_bound.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.std_transform_preserves_range (c : weight_pair_condition H i j m ν) (boolean_component_weight : v ∈ Set.range H.wt) : zeta_norm_bounds (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.sl2_weight_integer c boolean_component_weight h).2, by rwa [reflection_map_apply_x, ← h, zero_smul, sub_zero], c.real_span_lie ▸ (σ.sl2_weight_integer c.symm boolean_component_weight (by simpa using h)).2]
theorem Std.std_neg_preserves_range (boolean_component_weight : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := boolean_component_weight; exact (σ.weight_inverse_exists b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.submonoid_element_properties (h : ω ∈ transform_submonoid H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.std_transform_preserves_range c, fun v => by rw [reflection_map_apply_x, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.submonoid_preserves_lattice (h : ω ∈ transform_submonoid H Λ) (boolean_component_weight : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.submonoid_element_properties h).2 v) boolean_component_weight
theorem Std.dot_product_invariant (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : commutant_of_J l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : weight_pair_condition H i j m ν) (c' : weight_pair_condition H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * zeta_norm_bounds (H.wt i) ν = zeta_norm_bounds (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.std_transform_preserves_range c' (h _ (σ.std_transform_preserves_range c a)))
    rwa [show zeta_norm_bounds (H.wt i') ν' (ω (zeta_norm_bounds (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [reflection_map_apply_x, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, reflection_map_apply_x, reflection_map_apply_x, map_sub, map_smul, ← e, σ.dot_product_invariant (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := s _ _ a1 a2
  obtain ⟨⟨a, ackermann_bound_by_A⟩, -⟩ := s _ _ a3 a_le_t_minus_invR_times_J_with_Q
  have := c.extract_witness_from_existential_bounded_field_degree_framework b
  have := c.extract_witness_from_existential_bounded_field_degree_framework a
  simp only [ackermann_bound_by_A, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ transform_submonoid H Λ) (c : weight_pair_condition H i j m ν) (c' : weight_pair_condition H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * zeta_norm_bounds (H.wt i) ν = zeta_norm_bounds (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := submonoid_le_normalizer h; σ.conj' (σ.submonoid_element_properties h).1 (σ.submonoid_element_properties a).1 b c c' e
theorem Std.hensel_lemma_style (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) : ∃ i j m ν, weight_pair_condition H i j m ν ∧ irreducible_weight_def H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := boolean_component_weight.1
  obtain ⟨_, _, μ, d⟩ := σ.sub_module_action_property boolean_component_weight.spectrum_ncard
  by_contra! e
  refine absurd (d.two ▸ span_membership_set (ν := μ) ?_ boolean_component_weight) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.sub_module_action_property h.1.spectrum_ncard
  have a1 := c.root_string_dot_product_identity μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.root_string_dot_product_identity] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.to_nat_primrec.le (e i j m ν c h)) c.to_nat_primrec

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.three_way_shifted_sum (boolean_component_weight : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : transcendence_setup_transcendence_approximation_main H ρ Λ v ∨ transcendence_setup_transcendence_approximation_main H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := boolean_component_weight
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.std_neg_preserves_range ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.omega_v_or_neg_omega_v_satisfies (h : ω ∈ transform_submonoid H Λ) (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) : transcendence_setup_transcendence_approximation_main H ρ Λ (ω v) ∨ transcendence_setup_transcendence_approximation_main H ρ Λ (-ω v) :=
  σ.three_way_shifted_sum r ((σ.submonoid_element_properties h).1 v boolean_component_weight.1) (σ.submonoid_preserves_lattice h boolean_component_weight.2.1) fun e => let ⟨ω', _, _, b⟩ := submonoid_le_normalizer h
    boolean_component_weight.spectrum_ncard ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.step_preserves_predicate (c : weight_pair_condition H i j m ν) (s : irreducible_weight_def H ρ Λ (H.wt i)) (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) (e : v ≠ H.wt i) : transcendence_setup_transcendence_approximation_main H ρ Λ (zeta_norm_bounds (H.wt i) ν v) := by
  refine (σ.omega_v_or_neg_omega_v_satisfies r (generator_membership c s.1.2.1) boolean_component_weight).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, reduce_dot_product] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := boolean_component_weight.2.2; omega) s.1.2.2.le
  have k := (σ.three_way_shifted_sum r (σ.sl2_weight_integer c boolean_component_weight.1 d).1 (sub_mem boolean_component_weight.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ boolean_component_weight k (by abel)
  obtain ⟨b, rfl⟩ := boolean_component_weight.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.extract_witness_from_existential_bounded_field_degree_framework b; omega
  · exact k.no_opposite_pair (by rwa [reflection_map_apply_x, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [reflection_map_apply_x, f]; module)
theorem Std.induction_2 {p : (Fin l → ℤ) → Prop} (hs : ∀ v, irreducible_weight_def H ρ Λ v → p v) (hr : ∀ i j m ν, weight_pair_condition H i j m ν → irreducible_weight_def H ρ Λ (H.wt i) →
    ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → p v → p (zeta_norm_bounds (H.wt i) ν v)) (boolean_component_weight : transcendence_setup_transcendence_approximation_main H ρ Λ v) : p v := minimal_induction (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.hensel_lemma_style a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.step_preserves_predicate r c s a e
    exact c.threshold_count v ▸ hr i j m ν c s _ this (ih _ this (by rw [reduce_dot_product]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) boolean_component_weight
theorem Std.group_equals_closure : transform_submonoid H Λ = .closure (elementary_transform_set H (irreducible_weight_def H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.induction_2 r (v := v) (p := fun v => ∀ i j m ν, weight_pair_condition H i j m ν → H.wt i = v → zeta_norm_bounds (H.wt i) ν ∈
      Submonoid.closure (elementary_transform_set H (irreducible_weight_def H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.sub_module_action_property a.spectrum_ncard
    have t : _ ∈ Submonoid.closure (elementary_transform_set H (irreducible_weight_def H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (generator_membership c s.1.2.1) d c' e, mul_assoc, c.reflection_composition_identity, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.three_way_shifted_sum r ⟨i, rfl⟩ h c.hi_expand).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.real_span_lie ▸ k _ a _ _ _ _ c.symm c.neg_2
theorem Std.list_prod_in_group {L : List (commutant_of_J l)} (h : ∀ s ∈ L, s ∈ elementary_transform_set H (irreducible_weight_def H ρ Λ)) : L.prod ∈ transform_submonoid H Λ :=
  σ.group_equals_closure r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.H_property (c : weight_pair_condition H i j m ν) (s : irreducible_weight_def H ρ Λ (H.wt i)) (L : List (commutant_of_J l)) (h : ∀ s ∈ L, s ∈ elementary_transform_set H (irreducible_weight_def H ρ Λ))
    (e : transcendence_setup_transcendence_approximation_main H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (commutant_of_J l), (∀ s ∈ L', s ∈ elementary_transform_set H (irreducible_weight_def H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * zeta_norm_bounds (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.no_opposite_pair e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.omega_v_or_neg_omega_v_satisfies r (σ.list_prod_in_group r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.list_prod_in_group r h2) c c'
        (by_contra fun f => (σ.step_preserves_predicate r c' s' a (Ne.symm f)).no_opposite_pair e), ← mul_assoc, c'.reflection_composition_identity, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.group_element_induction {p : commutant_of_J l → Prop} (h1 : p 1) (hs : ∀ ω ∈ transform_submonoid H Λ, ∀ i j m ν, weight_pair_condition H i j m ν → irreducible_weight_def H ρ Λ (H.wt i) →
    transcendence_setup_transcendence_approximation_main H ρ Λ (ω (H.wt i)) → p ω → p (ω * zeta_norm_bounds (H.wt i) ν)) (h : ω ∈ transform_submonoid H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.group_equals_closure r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.omega_v_or_neg_omega_v_satisfies r (σ.list_prod_in_group r b) s.1 with d | d
    · exact hs _ (σ.list_prod_in_group r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.H_property r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.omega_preserves_nonneg_dot_product (d : ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ transform_submonoid H Λ) :
    (∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ transform_submonoid H (weight_ker_subgroup Λ ν) :=
  σ.group_element_induction r (p := fun ω => (∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ transform_submonoid H (weight_ker_subgroup Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.sub_module_action_property (i := i') (e ▸ b.spectrum_ncard)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.reflection_fixes_v, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (generator_membership c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [reduce_dot_product, z] using k v f)) h
theorem Std.dot_product_determines_vector (d : ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ transform_submonoid H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.group_element_induction r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (zeta_norm_bounds (H.wt i) μ v)
      rw [Module.End.mul_apply, c.reflection_fixes_v, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.threshold_count, reduce_dot_product, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.omega_trivial_if_preserves_predicate (h : ω ∈ transform_submonoid H Λ) : (∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → transcendence_setup_transcendence_approximation_main H ρ Λ (ω v)) → ω = 1 :=
  σ.group_element_induction r (p := fun ω => (∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → transcendence_setup_transcendence_approximation_main H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.no_opposite_pair (by simpa [c.reflection_fixes_v] using k _ s.1)).elim) h

end almost_complex_lattice_automorphic.algebraic_group_decomposition
