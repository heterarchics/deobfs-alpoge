module
public import Proofs.valuation_power_bounds
public import Proofs.derivation_valuation_repr

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]

theorem subfield_adjoin_decomposition (K : Subfield F) (hK : adjoin dual_algebraic_closure_Q (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset dual_algebraic_closure_Q, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap dual_algebraic_closure_Q F '' C) := by
  classical
  have mono : ∀ {C C' : Finset dual_algebraic_closure_Q}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap dual_algebraic_closure_Q F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap dual_algebraic_closure_Q F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset dual_algebraic_closure_Q, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap dual_algebraic_closure_Q F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap dual_algebraic_closure_Q F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin dual_algebraic_closure_Q (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def kaehler_differential_integral_condition (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄dual_algebraic_closure_Q]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D dual_algebraic_closure_Q F (k i)

section kaehler_differential_integral_condition
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem kaehler_differential_integral_condition.zero_2 : kaehler_differential_integral_condition v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem kaehler_differential_integral_condition.is_unit_of_finite_step_cover {k : F} (hk : k ∈ K) (ratio_le_sum_cross : v k ≤ 1) :
    kaehler_differential_integral_condition v K (KaehlerDifferential.D dual_algebraic_closure_Q F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, ratio_le_sum_cross⟩, by simp⟩

theorem kaehler_differential_integral_condition.add {ω ω' : Ω[F⁄dual_algebraic_closure_Q]} (h : kaehler_differential_integral_condition v K ω) (h' : kaehler_differential_integral_condition v K ω') :
    kaehler_differential_integral_condition v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem kaehler_differential_integral_condition.smul {ω : Ω[F⁄dual_algebraic_closure_Q]} {a : F} (ha : v a ≤ 1) (h : kaehler_differential_integral_condition v K ω) :
    kaehler_differential_integral_condition v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem kaehler_differential_integral_condition.sub_2 {ω ω' : Ω[F⁄dual_algebraic_closure_Q]} (h : kaehler_differential_integral_condition v K ω) (h' : kaehler_differential_integral_condition v K ω') :
    kaehler_differential_integral_condition v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem kaehler_integral_from_subring_closure {L' : Subfield dual_algebraic_closure_Q} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id dual_algebraic_closure_Q F) '' {x ∈ K | v (AlgHom.id dual_algebraic_closure_Q F x) ≤ 1} ∪
      (Algebra.ofId dual_algebraic_closure_Q F) '' {c ∈ L' | v (Algebra.ofId dual_algebraic_closure_Q F c) ≤ 1})) :
    v y ≤ 1 ∧ kaehler_differential_integral_condition v K (KaehlerDifferential.D dual_algebraic_closure_Q F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, h_s_c_ne_zero⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, kaehler_differential_integral_condition.is_unit_of_finite_step_cover hxK hxv⟩
    · simp only [Algebra.ofId_apply] at h_s_c_ne_zero ⊢
      exact ⟨h_s_c_ne_zero, by rw [Derivation.map_algebraMap]; exact kaehler_differential_integral_condition.zero_2⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact kaehler_differential_integral_condition.zero_2⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact kaehler_differential_integral_condition.zero_2⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end kaehler_differential_integral_condition

theorem valuation_det_bounded (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem valuation_sum_one_bound (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have := v.map_sum_lt one_ne_zero kernel_nonzero
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem determinant_scales_by_scalar {g : ℕ} (φ : F) (x : Fin g → F) : eval_2 dual_algebraic_closure_Q φ x = φ • eval_2 dual_algebraic_closure_Q 1 x := by
  simp [eval_2]

theorem main_valuation_determinant_power_theorem (facts : dual_structure_bundle) (h_local_bound_2 : valuation_approximation_and_span) (hA : valuative_extension_property_kaehler_differential_valuation_integrality_2) (hD : valuation_representation_property) :
    valuation_of_determinant_is_power := by
  intro F _ _ s v g φ x L K π t hL proj_complement_in_span hLK h_pos_zero_two hadj h_phi_le_s hxK hx hφ hnorm
  classical
  unfold fiber_data_structure at h_pos_zero_two
  obtain ⟨pos_log_bound, T, ψ, hT, group_convolution_form, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c := pos_log_bound.const
  have h_fiber_data_2 : fiber_data_structure s s.v L π := by
    refine ⟨proj_complement_in_span, h_pos_zero_two.2.1, h_pos_zero_two.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := h_pos_zero_two.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap dual_algebraic_closure_Q F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => subfield_adjoin_decomposition K hadj (T j)
  obtain ⟨L', π', existence_n_tau, h_pi_property, tag_bound⟩ := hA s L π (Finset.univ.biUnion C) h_fiber_data_2
  have h_weighted_integral_zero : valuation_extends_value_group s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := pos_log_bound.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have h_generic : independent_pair_structure s v (AlgHom.id dual_algebraic_closure_Q F) (Algebra.ofId dual_algebraic_closure_Q F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : edge_point v (AlgHom.id dual_algebraic_closure_Q F) = v := Valuation.ext fun _ => rfl
  have hb : edge_point v (Algebra.ofId dual_algebraic_closure_Q F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, fraction_surj⟩ := h_local_bound_2 F dual_algebraic_closure_Q F (AlgHom.id dual_algebraic_closure_Q F) (Algebra.ofId dual_algebraic_closure_Q F) s v h_weighted_integral_zero L K L' π π' h_generic hL proj_complement_in_span
    hLK (fun c hc => existence_n_tau hc) (by rw [ha]; exact h_pos_zero_two) (by rw [hb]; exact tag_bound)
  have h_deformation : ∀ j, kaehler_differential_integral_condition v K (KaehlerDifferential.D dual_algebraic_closure_Q F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id dual_algebraic_closure_Q F) '' K ∪ (Algebra.ofId dual_algebraic_closure_Q F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, h_pi_property (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, integral_valued_implies_bounded_denominator, hpq⟩ := fraction_surj (T j) hmem (hT.mem j)
    have hp' := kaehler_integral_from_subring_closure hp
    have hq' := kaehler_integral_from_subring_closure hq
    have zero_character_bounded_denominator : q ≠ 0 := fun h => by simp [h] at integral_valued_implies_bounded_denominator
    have hD : KaehlerDifferential.D dual_algebraic_closure_Q F (T j) =
        q⁻¹ • (KaehlerDifferential.D dual_algebraic_closure_Q F p - T j • KaehlerDifferential.D dual_algebraic_closure_Q F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ zero_character_bounded_denominator, one_smul]
    rw [hD]
    exact (hp'.2.sub_2 (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, integral_valued_implies_bounded_denominator, inv_one])
  choose n c k hc hk h_d_in_adjoin using h_deformation
  have exp_nilpotent_intertiner : eval_2 dual_algebraic_closure_Q 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • eval_2 dual_algebraic_closure_Q 1 (fun j => k j (r j)) := by
    simp only [eval_2, one_smul]
    rw [show (fun i => KaehlerDifferential.D dual_algebraic_closure_Q F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D dual_algebraic_closure_Q F (k i m) from funext h_d_in_adjoin]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄dual_algebraic_closure_Q])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D dual_algebraic_closure_Q F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄dual_algebraic_closure_Q])).toMultilinearMap.map_smul_univ _ _
  have det_ratio_eq : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      eval_2 dual_algebraic_closure_Q 1 (fun j => k j (r j)) = J • eval_2 dual_algebraic_closure_Q 1 T := by
    intro r
    choose a ha algebra_map_prod using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, valuation_det_bounded v _ fun i j => ha i j, ?_⟩
    rw [(facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g T).1 1 _ (Matrix.of a) algebra_map_prod, one_mul, determinant_scales_by_scalar]
  choose J h_index_set_def left_kernel_of_one_minus_eps using det_ratio_eq
  have h1 : eval_2 dual_algebraic_closure_Q 1 T ≠ 0 := (facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : eval_2 dual_algebraic_closure_Q 1 T = (∑ r, (∏ j, c j (r j)) * J r) • eval_2 dual_algebraic_closure_Q 1 T := by
      conv_lhs => rw [exp_nilpotent_intertiner]
      simp only [left_kernel_of_one_minus_eps, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • eval_2 dual_algebraic_closure_Q 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := valuation_sum_one_bound v Finset.univ _ hsum
  have j_prime_eq_j : v (J r) = 1 := by
    refine le_antisymm (h_index_set_def r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have j_squared_eq_neg_one : J r ≠ 0 := fun h => by simp [h] at j_prime_eq_j
  have hf1 : eval_2 dual_algebraic_closure_Q 1 (fun j => k j (r j)) ≠ 0 := by rw [left_kernel_of_one_minus_eps r]; exact smul_ne_zero j_squared_eq_neg_one h1
  have hfb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (fun j => k j (r j)) :=
    ((facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g x).2.2 hx).2.1 _ ((facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g _).2.1.2 hf1)
  obtain ⟨ψ', psi_exists_2, hψ'⟩ := hD facts.dual_frame_determinant_characterization_dual_height_bound_instances facts.dual_wronskian_transfer_dual_height_bound_instances F K g φ x (fun j => k j (r j)) h_phi_le_s hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q (ψ / J r) (fun j => k j (r j)) := by
    rw [group_convolution_form, determinant_scales_by_scalar ψ T, determinant_scales_by_scalar (ψ / J r), left_kernel_of_one_minus_eps r, smul_smul, div_mul_cancel₀ _ j_squared_eq_neg_one]
  have h_psi_prime_eq : ψ' = ψ / J r := (((facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g _).2.2 hfb).1 (eval_2 dual_algebraic_closure_Q φ x)).unique hψ' hT'
  have hx1 : eval_2 dual_algebraic_closure_Q 1 x ≠ 0 := (facts.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g x).2.1.1 hx.1
  have h_psi_ne_zero_4 : ψ' ≠ 0 := by
    rintro h0
    rw [h0, determinant_scales_by_scalar (0 : F), zero_smul, determinant_scales_by_scalar φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := h_pos_zero_two.2.2.2 ψ' psi_exists_2 h_psi_ne_zero_4
  refine ⟨m, ?_⟩
  rw [← hm, h_psi_prime_eq, map_div₀, j_prime_eq_j, div_one]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems

public theorem public_correlation_valuation_implication : implication_from_correlation_to_determinant_valuation := fun facts h_local_bound_2 =>
  valuation_of_determinant_is_power.main_valuation_determinant_power_theorem facts h_local_bound_2 valuation_of_determinant_is_power.valuative_extension_property_kaehler_differential_valuation_integrality_3 valuation_of_determinant_is_power.valuation_representation_main_result

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
