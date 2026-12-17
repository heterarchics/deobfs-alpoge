module
public import Proofs.dual_basis_filtration_transfer
public import Proofs.valuation_height_properties

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

namespace valuation_ring_hom_properties_2_3

section section_name_11

variable {R F : Type} [Field R] [Field F] (z : valuation_data_diophantine_approximation_framework_2 R F)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_subtraction {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem valuation_prod_respects_subring {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, valuation_maps_one_to_one_valuation_ring_hom_and_derivations z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, boolean_component_weight⟩ := ih h'
    have bilinear_form_add_left_pointwise_product_bilinear_shift := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem bilinear_form_add_left_pointwise_product_bilinear_shift hA, by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z bilinear_form_add_left_pointwise_product_bilinear_shift hA, boolean_component_weight]⟩

private theorem val_matrix_inverse {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha hinv
  rw [mul_inv_cancel₀ ha0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end section_name_11

section Bounds

variable {G : ℕ → ℕ}

private theorem good_function_lower_bound_valuation_ring_hom_properties_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem good_function_lower_bound_four (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact good_function_lower_bound_valuation_ring_hom_properties_3 hG _)

private theorem good_function_linear_growth (hG : good_function_structure_probabilistic_independence_bounds G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem iterate_two_step_bound (hG : good_function_structure_probabilistic_independence_bounds G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := good_function_lower_bound_four hG b
  have h := good_function_linear_growth hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem condition_monotone_in_parameters {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private theorem nonempty_valuation_ring_hom_properties_3 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K}
    {ι : Type} [DecidableEq ι] (group_morphism_eq_of_hom_eq : joint_extension_property) (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) :
    Nonempty (ramification_data_heights_valuations_kahler P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, homogeneous_poly_deriv_at_zero⟩ := group_morphism_eq_of_hom_eq k K P.L hK
  choose D hdc_2 h_d_eq_eval using fun j => homogeneous_poly_deriv_at_zero (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, pd_commutes_algebra_map := hdc_2
           pd_vanishes := fun j f => by simp [h_d_eq_eval] }⟩

end valuation_ring_hom_properties_2_3

open valuation_ring_hom_properties_2_3 in
theorem main_theorem_module_heights_valuations_kahler_3 : valuation_ring_hom_properties_2_3 := by
  intro auxiliary_inequality_main_result h_iterated_exp_prop h_theta_transform_2 h_extra_13 h_transpose_commute h_intro_hypothesis eq_inv_right h_last_intro hPow h_coeff h_intro_44 h_intro_21 h_intro_var h_extra_hypothesis_5 computable_expression h_valuation_norm intro_hypothesis_3 global_height
    h_intro_var_2_2 h_main_hypothesis G G' h_inj_result aux_param h_extra_29 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := h_inj_result.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := h_extra_13 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 1 ≤ 99) b).trans (h_inj_result.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valuation_height_bounds_4.height_nonneg_height_reduction_main_theorem _).trans
    hS.height_le
  have term_wzxwjk : G (G g) ≤ G' g := (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 2 ≤ 99) g).trans (h_inj_result.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => condition_monotone_in_parameters (hrep f hf) term_wzxwjk
    (mul_le_mul_of_nonneg_right (by exact_mod_cast term_wzxwjk) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have helper_prop_in_P : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have h_q_in_omega_set : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (helper_prop_in_P j) _) (h_q_in_omega_set j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.to_multilinear_map 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)
  obtain ⟨z', hz'⟩ := h_intro_44 F K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, complex_sign_to_zmod2⟩ := h_theta_transform_2 F K 𝓑 q M x P z P' z' h_coeff (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := h_iterated_exp_prop P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := nonempty_valuation_ring_hom_properties_3 (𝓑 := 𝓑) h_intro_21 hS.to_multilinear_map P'
  obtain ⟨𝒪⟩ := h_intro_var F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := h_intro_hypothesis F K 𝓑 M P' Y e
  obtain ⟨Φ₀, frac_ring_lift⟩ := h_intro_hypothesis F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, critical_value_set 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, boolean_component_weight⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = valuation_apply_x (x i₀) _ at boolean_component_weight
    rw [AlgHom.commutes, (hz'.const c).2] at boolean_component_weight
    rw [Function.iterate_zero, id, ← boolean_component_weight] at h
    simpa using h
  have h_nodal_eq_map : ∀ e' : ℕ, characteristic_polynomial_value P' e' ∈ z'.A ∧
      z'.val (characteristic_polynomial_value P' e') = ∏ j, ((e' : F) - valuation_apply_x (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.witt_polynomial_data_index_type), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - valuation_apply_x (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, boolean_component_weight⟩ := hz'.mem (.inl j) 𝓑.t (helper_prop_in_P j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [val_subtraction z' hc.1 hA, hc.2, boolean_component_weight]; rfl⟩
    obtain ⟨hA, boolean_component_weight⟩ := valuation_prod_respects_subring z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [characteristic_polynomial_value, boolean_component_weight]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∏ j, ((e' : F) - valuation_apply_x (q j) 𝓑.t) ≠ 0 := fun e' coroot_commutes_with_other_e =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' coroot_commutes_with_other_e).symm
  have h_ratio_in_oval : ∀ e₁ ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ e₂ ≤ Fintype.card 𝓑.witt_polynomial_data_index_type,
      characteristic_polynomial_value P' e₁ / characteristic_polynomial_value P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.witt_polynomial_data_index_type + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := h_nodal_eq_map e₁
    obtain ⟨hA₂, hv₂⟩ := h_nodal_eq_map e₂
    have h0 : z'.val (characteristic_polynomial_value P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z' hA₁ hinv, val_matrix_inverse z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.witt_polynomial_data_index_type →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' coroot_commutes_with_other_e
    obtain ⟨kernel_nonzero, h_intro_55⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', coroot_commutes_with_other_e, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = valuation_apply_x (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have h_u_leq_abs_a := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = valuation_apply_x (x i) 𝓑.t - e' := by
      rw [val_subtraction z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 kernel_nonzero
    have hinv := hz'.inv _ h_u_leq_abs_a h0
    rw [hS']
    exact ⟨hinv, by rw [val_matrix_inverse z' h_u_leq_abs_a h0 hinv, huv]; exact h_intro_55⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.witt_polynomial_data_index_type + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.corrected_derivative l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := h_transpose_commute auxiliary_inequality_main_result global_height F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have h_matrix_def_2 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrix_of_element (Y.derivative_element l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrix_of_element (Y.derivative_element l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := eq_inv_right auxiliary_inequality_main_result global_height F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := eq_inv_right auxiliary_inequality_main_result global_height F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) frac_ring_lift l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have h_i_max : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have local_cont_diff_congruence_2 : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := iterate_two_step_bound hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (good_function_lower_bound_valuation_ring_hom_properties_3 hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) _
      _ ≤ G' (g + k) := h_inj_result.2 _
      _ ≤ D := hD
  have key := h_last_intro G hG h_extra_29 h_main_hypothesis global_height h_intro_var_2_2 computable_expression h_valuation_norm intro_hypothesis_3 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' local_cont_diff_congruence_2 hL
    hcoeff h_matrix_def_2 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (h_ratio_in_oval e he 0 (Nat.zero_le _)) (h_ratio_in_oval 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← complex_sign_to_zmod2]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := iterate_two_step_bound hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.witt_polynomial_data_index_type)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((h_i_max.trans (by omega : g ≤ g + D)).trans (good_function_lower_bound_valuation_ring_hom_properties_3 hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (good_function_lower_bound_valuation_ring_hom_properties_3 hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) _
    _ ≤ G' (g + D) := h_inj_result.2 _

end valuation_height_bounds_4.heights_valuations_kahler
