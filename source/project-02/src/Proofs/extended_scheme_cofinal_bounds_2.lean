import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2
import Proofs.valuation_module_bounds_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem main_implication_5_extended_scheme_cofinal_bounds_3 : main_implication_5_extended_scheme_cofinal_bounds_2 := by
  intro extended_scheme_structure_instance _ h_sieve_weight L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η h_deformation hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_pow_le_pow_9 : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← h_deformation]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have h_det_bound_2 := norm_valuation_module_bounds.energy_vector extended_scheme_structure_instance hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← h_deformation, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.dependent_pair_type, ∃ (c : Ω) (y y' : valuation_subring_data_reduced_basis_valuation Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c ∧ ∀ a ∈ M.computable_with_exp_bound β, ((∃ a' ∈ M.computable_with_exp_bound β, ∃ a'' ∈ M.computable_with_exp_bound β,
        a = M.par β * a' + M.par (S.H_dominates_image β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := h_sieve_weight L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.is_match_at β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' h_smul_eq_2 using hch
  let mu : S.dependent_pair_type → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have coeff_membership : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [norm_valuation_module_bounds.val_sum_on_A extended_scheme_structure_instance hB hM (hy β) _ a q hq, norm_valuation_module_bounds.val_sum_on_A extended_scheme_structure_instance hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have mu_smul_eq : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using coeff_membership β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have mu_additive : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := coeff_membership β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have h_mu_additive : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := coeff_membership β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have h_valuation_bound_10 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 q :=
    fun β q hq => norm_valuation_module_bounds.prime_at_least_two extended_scheme_structure_instance hB hM h_det_bound_2 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, frame_sup_norm_reduced_basis_valuation X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.computable_with_exp_bound β, ∃ a'' ∈ M.computable_with_exp_bound β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.H_dominates_image β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (h_smul_eq_2 β hβ).2.2.2 _ (norm_valuation_module_bounds.one_relation_implies_mem extended_scheme_structure_instance hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have lift_zeros_mod_nilpotent : ∀ β ∈ P, ∃ m, (en m : S.dependent_pair_type) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have h_generic : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ frame_sup_norm_reduced_basis_valuation X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, frame_derivative_formula⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := norm_valuation_module_bounds.one_relation_implies_mem extended_scheme_structure_instance hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have h_c_prime_3 : ((en j : S.dependent_pair_type) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [frame_derivative_formula (en j) (en j).2] at e1 e2
    simp only [h_c_prime_3] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ card_le_k phi_coeff_eq_2 h_phi_eq_sum using h_generic
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ h_pow_le_pow_9]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact h_phi_eq_sum i j
  have h_dim_bound_10 : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (norm_valuation_module_bounds.identity_matrix_entry_norm b.1 i j))
  have det_bound_divisibility := norm_valuation_module_bounds.det_norm_eq_one_perturbation b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at det_bound_divisibility; exact zero_ne_one det_bound_divisibility
  have hinv := norm_valuation_module_bounds.inverse_matrix_entry_norm_bound b.1 G h_dim_bound_10 det_bound_divisibility
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have h_taylor_eq : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (card_le_k j)
  have h_sym : ∀ i, frame_sup_norm_reduced_basis_valuation X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (norm_valuation_module_bounds.norm_sum_le_sup b.1 h_det_bound_2 _ _ fun j => Submodule.smul_mem _ _ (card_le_k j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [norm_valuation_module_bounds.submodule_smul_eq_map b.1 h_det_bound_2 _ (card_le_k j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (phi_coeff_eq_2 j)
  have h_mu_orthogonality : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [coeff_membership _ _ _ card_le_k]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [mu_additive β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using mu_smul_eq β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [mu_smul_eq β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have h_w_le_x : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', orthogonal_bracket_yields_scalar, -, h_witness_3⟩ :=
    (extended_scheme_structure_instance.combined_axioms.norm Ω F F b.1).sub (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0) W' h_det_bound_2 h_w_le_x
  have he := norm_valuation_module_bounds.norm_bound_append_left b.1 h_witness_3
  have euler_eval_in_span : ∀ l, e l ∈ W' := fun l => orthogonal_bracket_yields_scalar ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have h_valuation_subring_2 : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using h_taylor_eq i
    | right l => simpa [h] using (euler_eval_in_span l).1
  have hypothesis_name : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [coeff_membership _ _ _ h_valuation_subring_2, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, h_mu_orthogonality, (euler_eval_in_span _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have h_orth_basis : orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) h := by
    refine norm_valuation_module_bounds.norm_bound_from_val_and_coefficient b.1 h_det_bound_2 h h_valuation_subring_2 (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using h_sym i
      | right l => simp [h, he.apply l]
    · have frame_derivative_formula : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_valuation_subring_2 j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := h_valuation_bound_10 (en m) _ frame_derivative_formula
        rwa [hypothesis_name, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have h_k_exists : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_taylor_eq m)
        have coroot_commutes_with_other_e : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (norm_valuation_module_bounds.coordinate_norm_upper_bound b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [coroot_commutes_with_other_e]
        refine (norm_valuation_module_bounds.height_bound_sub b.1 h_det_bound_2 frame_derivative_formula h_k_exists).trans (max_le le_rfl ?_)
        refine (norm_valuation_module_bounds.norm_sum_le_sup b.1 h_det_bound_2 _ _ fun m => Submodule.smul_mem _ _ (h_taylor_eq m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [norm_valuation_module_bounds.submodule_smul_eq_map b.1 h_det_bound_2 _ (h_taylor_eq m)]
        exact (mul_le_of_le_one_right zero_le (h_sym m)).trans (hleft m)
  have span_range_eq : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 h_valuation_subring_2)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_taylor_eq m)
      have weight_bounded : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := lift_zeros_mod_nilpotent β hβ
        rw [h_mu_additive _ _ _ hq hsum, coeff_membership _ _ _ h_taylor_eq]
        simp only [h_mu_orthogonality]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← orthogonal_bracket_yields_scalar] at weight_bounded
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub weight_bounded) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have h_factorization_11 : ρ = P.card + r := by
    rw [← hρ]
    exact has_orthogonal_basis.finrank_eq_span_dim h_orth_basis span_range_eq
  have hpos : 0 < P.card + r := h_factorization_11 ▸ hρ ▸ norm_valuation_module_bounds.quotient_module_positive_finite_rank extended_scheme_structure_instance hg
  subst h_factorization_11
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.dependent_pair_type → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.H_dominates_image β ∈ P then Fin.castAdd r (en.symm ⟨S.H_dominates_image β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (h_smul_eq_2 _ (en m).2).1
  have h_scaled_eq : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have h_linear_indep_5 : LinearIndependent Ω η' := by
    have := h_orth_basis.linear_independent_preserved.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have in_x_ball : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (h_taylor_eq m)
    | right l => simpa [η'] using (euler_eval_in_span l).1
  have h_io_cast_add : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, h_det_ne_zero_15, hm⟩ := norm_valuation_module_bounds.equiv_between_generators η η' hind h_linear_indep_5 fun i => h_deformation ▸ in_x_ball i
  refine ⟨m, w, io, h_det_ne_zero_15, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, norm_valuation_module_bounds.of_option extended_scheme_structure_instance hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_scaled_eq]
    exact h_orth_basis
  · refine norm_valuation_module_bounds.norm_bound_from_spanning_set b.1 _ η' h_linear_indep_5 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : frame_sup_norm_reduced_basis_valuation X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [norm_valuation_module_bounds.submodule_smul_eq_map b.1 h_det_bound_2 _ (h_taylor_eq m)]
          exact (mul_le_of_le_one_right zero_le (h_sym m)).trans (h_smul_eq_2 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (h_taylor_eq m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (h_taylor_eq m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := lift_zeros_mod_nilpotent β hβ
        rw [mu_smul_eq _ _ _ (h_taylor_eq m), h_mu_orthogonality]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(euler_eval_in_span l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (euler_eval_in_span l).1 (he.apply l).le).2 ?_⟩
        rw [(euler_eval_in_span l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, h_q_bound_3⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [span_range_eq]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (norm_valuation_module_bounds.coordinate_norm_upper_bound b.1 h_orth_basis a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (h_q_bound_3 _ (en m).2)
        rwa [hypothesis_name, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := norm_valuation_module_bounds.of_option extended_scheme_structure_instance hB hM hP β hβ
      have h_support_finite_13 : S.H_dominates_image (S.H_dominates_image β) ∈ P := by rw [S.involution_is_identity]; exact hβ
      simp only [io, hβ, hβ', h_support_finite_13, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.involution_is_identity β)
    · by_cases hβ' : S.H_dominates_image β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.involution_is_identity]
  · intro β hβ β' hβ' fiber_card_bound_2
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at fiber_card_bound_2
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ fiber_card_bound_2))
  · intro β hβ
    obtain ⟨m, rfl⟩ := lift_zeros_mod_nilpotent β hβ
    rw [h_io_cast_add]
    simpa [w] using (h_smul_eq_2 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (h_io_cast_add m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := lift_zeros_mod_nilpotent β hβ
    rw [congrFun h_scaled_eq j, h_io_cast_add]
    have integral_closure_radical := norm_valuation_module_bounds.one_relation_implies_mem extended_scheme_structure_instance hB hM (h_valuation_subring_2 j) (h_orth_basis.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.computable_with_exp_bound (en m) := by
      split_ifs
      · exact norm_valuation_module_bounds.module_closed_under_subtraction extended_scheme_structure_instance integral_closure_radical (norm_valuation_module_bounds.one_in_module extended_scheme_structure_instance _)
      · rw [sub_zero]
        exact integral_closure_radical
    refine ((h_smul_eq_2 _ (en m).2).2.2.2 _ hz).2 ?_
    have h_mu_def_2 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, h_mu_orthogonality]
      | right l =>
        simp only [h, Fin.append_right, (euler_eval_in_span l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have frame_derivative_formula : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.val_subtraction extended_scheme_structure_instance.def_X (integral_closure_radical.1 x hx) ((norm_valuation_module_bounds.one_in_module extended_scheme_structure_instance _).1 x hx), x.ring_hom_preserves_one_discriminant_height_main extended_scheme_structure_instance.def_X]
      · rw [sub_zero, sub_zero]
    rw [frame_derivative_formula _ (hy _), frame_derivative_formula _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := h_mu_def_2
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
