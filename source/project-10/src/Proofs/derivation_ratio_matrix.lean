module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.field_lifting_and_implicit_function
open Module diophantine_approximation_height_bounds Filter Matrix bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

def derivation_ratio_matrix {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem derivation_ratio_matrix_det_nonzero_preserved {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0) : ((derivation_ratio_matrix v f).map j).det ≠ 0 := by
  have e : ((derivation_ratio_matrix v f).map j).det = j (derivation_ratio_matrix v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem derivation_ratio_vector_identity {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (derivation_ratio_matrix v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, derivation_ratio_matrix, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem derivation_action_matrix_product {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    log_deriv_pairing (fun k => j (f k)) h u = c ⬝ᵥ ((derivation_ratio_matrix v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (derivation_ratio_matrix v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [derivation_ratio_vector_identity j v u c hu f k]

theorem left_right_inverse_uniqueness {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem fiber_data_exists {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.fiber_data_structure Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.field_lifting_and_implicit_function

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter Matrix bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.field_lifting_and_implicit_function

theorem complex_lift_descent_property : step_implies_descent_from_hypotheses := by
  intro values adjoin lie_algebra_derivation labeled_polynomial_extension sum_elim_reindex power_param 𝒮 X Φ r v μ hΦ boolean_component_weight ⟨θ, hθ, h_rho_short⟩
  classical
  obtain ⟨-, -, -, values_result, -, h_values, -, h_values_last⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, wronskian_determinant_diophantine_approximation_framework_2_2 v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := h_rho_short.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := derivation_ratio_matrix_det_nonzero_preserved X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (derivation_ratio_matrix v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((derivation_ratio_matrix v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have h_deriv_bound_4 : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have h_map_eq_pb : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (derivation_ratio_matrix v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((derivation_ratio_matrix v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := lie_algebra_derivation 𝒮 X X' j r v hj boolean_component_weight.1
  have hA₀ := derivation_ratio_matrix_det_nonzero_preserved j v f₀ hf₀
  have h_normal_form : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_tendsto_sum⟩ := hsurj (y ᵥ* ((derivation_ratio_matrix v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [derivation_ratio_vector_identity j v u _ h_tendsto_sum, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← derivation_ratio_vector_identity j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨uniform_exponent_for_power_equality_in_number_fields, cn, b, h_reduce, derivation_valuation_transfer_from_hypotheses, hb, h_deformation, height_prop, existence_of_differentiable_determinant_function, group_convolution_form, delta_bound_hypothesis, det_bound_divisibility⟩ :=
    labeled_polynomial_extension X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv boolean_component_weight) ⟨i₀, hg₁⟩ h_normal_form hsep
  have h_forall_b_y : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have h_presheaf_map : ∀ x, b x ∈ W := fun x => h_deformation ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin uniform_exponent_for_power_equality_in_number_fields ⊕ Fin cn) ⊕ Unit)
  have h_b_prime : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← h_deformation]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have h_indep_pair_8 : X'.vertical_independent fun a => b (e.symm a) := ⟨fun a => h_forall_b_y _ (h_presheaf_map _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, cone_satisfaction⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ wronskian_determinant_diophantine_approximation_framework_2_2 v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => wronskian_determinant_diophantine_approximation_framework_2_2 v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨monomial_basis_function, squared_polynomial_bound⟩ : ∃ monomial_basis_function : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (derivation_ratio_matrix v fun k => (F k : X.K)).map j *ᵥ monomial_basis_function F = (derivation_ratio_matrix v f₀).map j *ᵥ g :=
    ⟨fun F => ((derivation_ratio_matrix v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((derivation_ratio_matrix v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (derivation_ratio_matrix_det_nonzero_preserved j v _ ((cone_satisfaction F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, h_tower_exists⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), monomial_basis_function F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', diagonalize_cover_result, hsub⟩ := fiber_data_exists X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have h_eps_bound_2 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have h_log_deriv_eq : ∀ p ∈ 𝒯, (∀ x, log_deriv_pairing p.1 p.2 (b x) = log_deriv_pairing (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (h_tower_exists p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (h_presheaf_map x)
      exact (derivation_action_matrix_product j v (b x) c hc _ (monomial_basis_function F)).trans
        ((congrArg (c ⬝ᵥ ·) (squared_polynomial_bound F hF)).trans (derivation_action_matrix_product j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have h_closed_bound : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((derivation_ratio_matrix v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (monomial_basis_function F k))) ∧
      ((((derivation_ratio_matrix v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have coeff_bound_2 : θ = (derivation_ratio_matrix v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (monomial_basis_function F k)) :=
      calc θ = (derivation_ratio_matrix v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (derivation_ratio_matrix v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ h_deriv_bound_4
        _ = _ := by rw [mulVec_smul, mulVec_smul, h_map_eq_pb, h_map_eq_pb, squared_polynomial_bound F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (derivation_ratio_matrix v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at coeff_bound_2 ⊢
    have effective_transfer_property_holds : B.det ≠ 0 := hB ▸ derivation_ratio_matrix_det_nonzero_preserved X.ι v _ ((cone_satisfaction F).1 hF)
    have choose_sum_decomposition : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (monomial_basis_function F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (monomial_basis_function F k))) :=
      Filter.eventually_all.2 fun a => (h_values (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (monomial_basis_function F k))).mono
        fun i h => h.1
    have embed_mul_preserves_relation : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (monomial_basis_function F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (monomial_basis_function F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [choose_sum_decomposition, embed_mul_preserves_relation, h_values_last (Fin r) B, values_result _ effective_transfer_property_holds] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [coeff_bound_2]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (monomial_basis_function F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.valid_row_add_condition i w (p.1 k) ∧
      weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [h_rho_short, h_closed_bound] with i hi hl w
    obtain ⟨f, c, hfc, hf, h_continuous_theta⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (cone_satisfaction F).2 hf
    have hcd := left_right_inverse_uniqueness _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (monomial_basis_function F k)))
      fun a => (h_continuous_theta a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), monomial_basis_function F), (h_tower_exists _).2 ⟨F, hF, rfl⟩, fun k => ⟨h_eps_bound_2 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (monomial_basis_function F k))) ≤ _
      calc _ = weighted_norm_adelic_transcendence_setup w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have cl_plus_aj_bound := power_param 𝒮 X' Φ' r uniform_exponent_for_power_equality_in_number_fields cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 diagonalize_cover_result
    ⟨fun a => h_forall_b_y _ (h_presheaf_map a), hb⟩ h_indep_pair_8 hi₀ (by rw [h_deformation, h_b_prime]) (by rw [h_deformation]; exact hinv boolean_component_weight) existence_of_differentiable_determinant_function group_convolution_form delta_bound_hypothesis
    det_bound_divisibility h_log_deriv_eq homogeneous_form_eval_diophantine_approximation_main_2
  have size_bound_2 := sum_elim_reindex 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ diagonalize_cover_result h_eps_bound_2 boolean_component_weight.1 h_indep_pair_8 (by rw [h_b_prime]; exact hW)
  refine ⟨X', Φ', uniform_exponent_for_power_equality_in_number_fields, fun a => b (.inl (.inl a)), by simpa using h_reduce, diagonalize_cover_result, ⟨⟨fun a => h_forall_b_y _ (h_presheaf_map _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => height_prop _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using derivation_valuation_transfer_from_hypotheses : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold structure_submodule_embedding_data.defect_at_b at size_bound_2 ⊢
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
