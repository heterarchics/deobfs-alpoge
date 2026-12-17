import Proofs.local_norm_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem nat_pair_monotone (T : hypotheses) (h2 : norm_compatibility_property) : uniform_statement_scheme_scheme_height_bounds fun _ Ω _ _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω),
    ∀ η ∈ bounded_degree_set X β 2, ∀ a, β (prod_mk_2 X b (u a) η) ≤ Real.exp (sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u 1) := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u η hη a
  obtain ⟨-, p1⟩ := T.val.pole Ω (weight_function_sieve_bilinear_intersection_axioms β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  obtain ⟨Λ, a1, a2⟩ := T.val.valuation_coeff_decomp Ω F X s b hb β.1 η hη.1
  rw [a2]
  refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
  have a3 : β.1 (Λ π) ≤ 1 := by
    exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB X β hg s b hb 2 two_pos _ hη.1)).trans
      (NNReal.coe_le_coe.mpr hη.2)
  rw [map_mul]
  refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
  have a_le_t_minus_invR_times_J_with_Q := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
  rwa [Matrix.det_unique] at a_le_t_minus_invR_times_J_with_Q

def local_independence_condition : Prop := uniform_statement_scheme_scheme_height_bounds fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type) (w : Ω) (θ : ℝ), 0 ≤ θ → full_reduction_structure_axioms X β M →
  S.degree_parity_condition → P ⊆ S.two_element_finset → (∀ γ ∈ P, S.tail_span γ ∉ P) → (∀ γ ∈ P, M.approx_condition_D β γ w) →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = prod_mk_2 X b (u a) η) → (∀ η ∈ eta_set_definition X β M P w, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    good_model_structure_scheme_height_bounds X β M P ∧ drop (norm_closure β (eta_set_definition X β M P w))
      (norm_closure β (eta_set_definition X β M P w) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η)) (X.R 2 0) ≤
        θ + sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u r - sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β) b u 1

theorem local_independence_holds (T : hypotheses) (hL : height_condition_complex) (hc : loc_quadratic_approximation_transfer) (hd : local_linear_map_bound) : local_independence_condition := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P w θ hθ hM hS h1 h2 h3 hξ ho
  have li := hL L Ω F t₀ hB hg X β S M hM hS
  have nd : ∀ γ ∈ P, γ ∈ S.count_in_N := fun γ h => (Finset.mem_filter.mp (h1 h)).1
  have hP : good_model_structure_scheme_height_bounds X β.1 M P := ⟨hM, nd, fun γ => by
    obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, fun γ _ => by
    obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl P h1 h2 fun γ' => if γ' = γ then 1 else 0
    exact ⟨s, s1.1, s1.2, s2⟩⟩
  obtain ⟨S', M', P', p1, p2⟩ := hc L Ω F t₀ hB X β S M hM.pre P (fun _ => w) hP
    (fun γ h => ⟨nd γ h, fun h' => ((T.loc.skel L S).2.2.2.2.1 hS γ (nd γ h)).1.mp (h1 h) (h1 h')⟩) h3
  have e : eta_set_definition X β.1 M P w = special_element_set_scheme_height_bounds_3 X β.1 M' P' := Set.ext fun φ => ((p2 φ).trans and_assoc).symm
  rw [e] at ho ⊢
  exact ⟨hP, hd L Ω F t₀ hB X β hg s b hb r u ξ S' M' P' θ hθ p1 hξ ho⟩

theorem global_bound_from_local_localization_main_results (T : hypotheses) (h2 : norm_compatibility_property) (hd : local_independence_condition) : linear_functional_approximation_property := by
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.extended_scheme_structure_instance.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.extended_scheme_structure_instance.upper_range_set_is_closed L Ω F t₀ hB hg C β
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ 1 _
    (T.val.pole Ω (weight_function_sieve_bilinear_intersection_axioms β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)).1 hM hS (by simp) (by simp) (by simp) hξ
    fun η hη a => hξ a η hη.1 ▸ nat_pair_monotone T h2 L Ω F t₀ hB C.X β hg s b hb r u η ⟨hη.1, hη.2.1⟩ a
  refine ⟨S, M, ∅, 1, hP, by simp, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * genus_2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at h
  simpa using (mul_le_mul_of_nonneg_left h g2).trans (le_add_of_nonneg_right hε.le)

theorem linear_retraction_existence (T : hypotheses) {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] {X : Frame k K} {s : ℕ}
    {b : Fin s → k} (hb : tower_solution X b) {β : Valuation k ℝ≥0} {w n : ℕ} {e : Fin n → K} {δ : ℝ}
    (h : witt_congruence_pair (weight_function_sieve_bilinear_intersection_axioms β) X b w e δ) : ∃ ρ : K →ₗ[k] Fin n → k, ∀ c, ρ (∑ j, c j • e j) = c := by
  have z := (T.val.double_variable_polynomial_map k K X s b hb (weight_function_sieve_bilinear_intersection_axioms β) (fun _ => NNReal.coe_nonneg _) (by simp [weight_function_sieve_bilinear_intersection_axioms]) (by simp [weight_function_sieve_bilinear_intersection_axioms]) w 0
    (zero_mem _) 0).2.2
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination k e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun c hc => funext fun j => by
      have := (le_ciSup (Finite.bddAbove_range fun j => weight_function_sieve_bilinear_intersection_axioms β (c j)) j).trans (h.2 c).1
      rw [← Fintype.linearCombination_apply, hc, show pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w 0 = 0 by simpa [weight_function_sieve_bilinear_intersection_axioms] using z, mul_zero] at this
      exact (map_eq_zero β).mp (NNReal.coe_injective (this.antisymm (NNReal.coe_nonneg _))))
  exact ⟨ρ, fun c => LinearMap.congr_fun hρ c⟩

theorem exp_inequality_equivalence {x : ℝ≥0} (hx : x ≠ 0) (y : ℝ≥0) (θ : ℝ) : y ≤ Real.exp (θ + neg_log x) ↔ x * y ≤ Real.exp θ := by
  have c : (0 : ℝ) < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)
  rw [Real.exp_add, neg_log, Real.exp_neg, Real.exp_log c, le_mul_inv_iff₀ c, mul_comm]

theorem main_theorem_52 (T : hypotheses) (convolution_shift_identity_witt_vector_measure : local_determinant_valuation_bound) (hb : local_graded_module_axiom) (hm : local_existence_statement) (hs : noncontracting_embedding) (hS : Span) (hu : local_approximation_extension)
    (h2 : norm_compatibility_property) (h4 : scale_params) (h5 : local_multiplication_closure_localization_main_results) (hd : local_independence_condition) : main_inductive_bound_property_scheme_height_bounds := by
  intro g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, (2 * g - 2) * (4 * dim g 2 + 5 : ℕ), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b commutator_in_r rfl r ν m u ξ G q α δ θ hν hm' a0 a1 hδ hθ hξ hc ht ε hε
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = 2 * genus_2 Ω F - 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * dim (genus_2 Ω F) 2 + 5 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = power_ring_hom (weight_function_sieve_bilinear_intersection_axioms β.1) q := ⟨_, rfl⟩
  have g2 : 0 < χ := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  have mid : ∀ x y : ℝ, x < y → ∃ c : Ω, β.1 c ≠ 0 ∧ x < neg_log (β.1 c) ∧ neg_log (β.1 c) < y := fun x y h => by
    obtain ⟨c, c0, c1, c2⟩ := ring_hom_data.measure_density_intermediate_value hB β (s := ⟨Real.exp (-y), (Real.exp_pos _).le⟩)
      (s' := ⟨Real.exp (-x), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
    have matrix_divisibility_implies_subspace_preservation : (0 : ℝ) < β.1 c := (Real.exp_pos _).trans c1
    exact ⟨c, (map_ne_zero _).mpr c0, lt_neg.mp ((Real.log_lt_iff_lt_exp matrix_divisibility_implies_subspace_preservation).mpr c2),
      neg_lt.mp ((Real.lt_log_iff_exp_lt matrix_divisibility_implies_subspace_preservation).mpr c1)⟩
  have lt : ∀ {x y : ℝ≥0}, x ≠ 0 → y ≠ 0 → neg_log x < neg_log y → y < x := fun hx hy h =>
    lt_of_not_ge fun h' => h.not_ge ((valuation_antitone_reduced_basis_valuation_3 hy hx).mpr h')
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = χ * (n + 3) * η := ⟨ε / (χ * (n + 3)), by positivity, by field_simp⟩
  obtain ⟨κ, drop_first_var_aeval, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := mid δ (δ + η) (by linarith)
  have unit_shift_lemma : β.1 κ ≤ 1 := ((valuation_pos_iff_lt_one_reduced_basis_valuation drop_first_var_aeval).mp (hδ.trans_lt ceiling_quotient_formula)).le
  have pair_four_eq_neg_2 : β.1 κ * Real.exp δ ≤ 1 :=
    ((exp_inequality_equivalence drop_first_var_aeval ⟨_, (Real.exp_pos δ).le⟩ 0).mp (Real.exp_le_exp.mpr (by linarith))).trans_eq Real.exp_zero
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b commutator_in_r w _ (G w) δ κ
    (by simp at hw; omega) pair_four_eq_neg_2 (hc.of_target w hw)
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := hs L Ω F t₀ hB X β hg η hη
  have interleaved_element_construction := hb L Ω F t₀ hB X β S M hM.pre
  have m0 : β.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have m1 := (valuation_pos_iff_lt_one_reduced_basis_valuation m0).mpr hE.small.2
  have residual_vector : β.1 κ ^ n * β.1 μ ^ 2 ≠ 0 := by simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', drop_first_var_aeval, m0]; simp
  obtain ⟨y, hy⟩ : ∃ y, y = neg_log (β.1 κ ^ n * β.1 μ ^ 2) := ⟨_, rfl⟩
  have parameter_y_at_least_one : y = n * neg_log (β.1 κ) + 2 * neg_log (β.1 μ) := by
    rw [hy, log_mul_nonneg (pow_ne_zero _ drop_first_var_aeval) (pow_ne_zero _ m0), log_pow_nonneg, log_pow_nonneg]
    rfl
  have y2 : 0 ≤ y := parameter_y_at_least_one ▸ add_nonneg (mul_nonneg n.cast_nonneg (hδ.trans ceiling_quotient_formula.le)) (by linarith)
  have pl := nat_pair_monotone T h2 L Ω F t₀ hB X β hg s b commutator_in_r r u
  have x1 := le_max_left θ (sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β.1) b u 1 - α * τ)
  have C0prime_lower_bound := le_max_right θ (sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β.1) b u 1 - α * τ)
  have n0_cubed_le_n : α * y ≤ y := mul_le_of_le_one_left y2 a1
  obtain ⟨P, w, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ : ∃ (P : Finset S.dependent_pair_type) (w : Ω), P ⊆ E ∧ (∀ γ ∈ P, M.approx_condition_D β.1 γ w) ∧
      (∀ φ ∈ eta_set_definition X β.1 M P w, ∀ a, β.1 (ξ a φ) ≤ Real.exp (max θ (sup_det_log_bound (weight_function_sieve_bilinear_intersection_axioms β.1) b u 1 - α * τ) + η + y)) ∧
      ∑ γ ∈ P, neg_log (β.1 w) ^ 2 / M.edge_length γ ≤ (α ^ 2 * ∑ i ∈ Finset.range ν, (1 / m i : ℝ)) * τ := by
    rcases le_or_gt (α * (τ - y)) 0 with h | h
    · exact ⟨∅, 1, by simp, by simp, fun φ hφ a => hξ a φ hφ.1 ▸ (pl φ ⟨hφ.1, hφ.2.1⟩ a).trans
        (Real.exp_le_exp.mpr (by linarith)), mul_nonneg (by positivity) (hτ ▸ le_max_left _ _)⟩
    have t1 : 0 < τ - y := (pos_iff_pos_of_mul_pos h).mp (a0.lt_of_ne fun e => by simp [← e] at h)
    have q0 : β.1 q ≠ 0 := (map_ne_zero _).mpr hc.ne
    have t2 : τ = neg_log (β.1 q) := hτ.trans (max_eq_right_of_lt
      ((lt_max_iff.mp ((show 0 < τ by linarith).trans_eq hτ)).resolve_left (lt_irrefl _)))
    obtain ⟨l, c, g, hl⟩ := hm L Ω F t₀ hB hg X β S M hM hE.degree_parity_cond E hE.pair_to_index
    have c0 : ∀ γ ∈ E, β.1 (c γ) ≠ 0 := fun γ h => (map_ne_zero _).mpr (hl.size γ h).1
    have c2 : ∀ γ ∈ E, M.edge_length γ = neg_log (β.1 (c γ)) := fun γ h => congrArg neg_log (hl.size γ h).2.symm
    obtain ⟨ρ, hρ⟩ := linear_retraction_existence T commutator_in_r (hc.of_target 32 (by simp))
    have hν' : ν ≤ dim (genus_2 Ω F) 32 := hν.trans (Nat.mul_le_mul_right _ (by norm_num))
    have co : ∀ (t : ℕ → ℝ≥0) φ, represents (weight_function_sieve_bilinear_intersection_axioms β.1) (G 32) ν (fun j => Real.exp δ * t j) φ → ∀ i : Fin ν,
        β.1 (κ * ρ φ (i.castLE hν')) ≤ t i := by
      rintro t _ ⟨c, rfl, hc⟩ i
      rw [hρ, map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
      exact (mul_le_mul_of_nonneg_left (hc _ i.2) (NNReal.coe_nonneg _)).trans
        (mul_assoc (β.1 κ : ℝ) _ _ ▸ mul_le_of_le_one_left (NNReal.coe_nonneg _) pair_four_eq_neg_2)
    have sp := hS L Ω F t₀ hB hg X β S M hM E μ hE
    obtain ⟨σ, σ1, σ2, σ3⟩ := subsidiary_local_result convolution_shift_identity_witt_vector_measure hl (interleaved_element_construction 32).2.2.1 ((interleaved_element_construction 2).2.2.2 30)
      (fun γ h => (valuation_pos_iff_lt_one_reduced_basis_valuation (c0 γ h)).mp (c2 γ h ▸ m1.trans (hE.len γ h).2)) G q κ μ m
      (fun i => .proj (i.castLE hν') ∘ₗ ρ) (Fin.castLE hν') hν unit_shift_lemma hE.small.2.le hm'
      (hn ▸ lt residual_vector q0 (by linarith)) sc
      (fun i j => by simpa [Pi.single_apply, eq_comm] using congrFun (hρ (Pi.single j 1)) (i.castLE hν'))
      (Fin.castLE_injective _) (fun i j j' k => co (fun j => β.1 q ^ m j) _ (ht.wr j j' k) i)
      (fun i j k hj => co (fun _ => β.1 q) _ (ht.sq j k hj) i) sp
    obtain ⟨w, kronecker_delta_index, period_matrix_col0, between_points_inequality⟩ := mid _ _ (max_lt h (sub_lt_self _ hη))
    rw [max_lt_iff] at period_matrix_col0
    have weight_vector_root_height_bounds_3_3 := (valuation_pos_iff_lt_one_reduced_basis_valuation kronecker_delta_index).mp period_matrix_col0.1
    have n1 : ∀ i : Fin ν, (1 : ℝ) ≤ m i := fun i => Nat.one_le_cast.mpr (hm' i)
    have shift_two_2 : ∀ i : Fin ν, m i * (τ - y) ≤ M.edge_length (σ i) := fun i => by
      have := (valuation_antitone_reduced_basis_valuation_3 (pow_ne_zero _ q0) (mul_ne_zero residual_vector (c0 _ (σ2 i).1))).mpr (hn ▸ (σ2 i).2)
      rw [log_mul_nonneg residual_vector (c0 _ (σ2 i).1), log_pow_nonneg, ← t2, ← hy, ← c2 _ (σ2 i).1] at this
      nlinarith [n1 i]
    have sub : Finset.univ.image σ ⊆ E := Finset.image_subset_iff.mpr fun i _ => (σ2 i).1
    refine ⟨_, w, sub, Finset.forall_mem_image.mpr fun i _ => ⟨weight_vector_root_height_bounds_3_3, fun _ => ?_⟩, fun φ hφ a => ?_, ?_⟩
    · refine (hl.size _ (σ2 i).1).2 ▸ lt kronecker_delta_index (c0 _ (σ2 i).1) ?_
      nlinarith [n1 i, shift_two_2 i, c2 _ (σ2 i).1]
    · choose! e e1 e2 using hφ.2.2
      obtain ⟨f1, f2⟩ := hl.split le_rfl (interleaved_element_construction 2).2.2.1 sub e (fun γ h => (e1 γ h).trans weight_vector_root_height_bounds_3_3.le) ⟨hφ.1, hφ.2.1⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ - ∑ γ ∈ Finset.univ.image σ, e γ • g 2 γ := ⟨_, rfl⟩
      rw [← hψ] at f1 f2
      have determinant_nat_abs := span_membership_valuation_bounds.two_pow_q_le_C unit_shift_lemma (2 * dim (genus_2 Ω F) 2)
      have parametric_hypotheses_imply_cardinality_bound := (interleaved_element_construction 2).2.2.1 (negative_part_smul determinant_nat_abs (element_in_span_localization_main_results f1))
      have s2 := (sc 2 (by simp)).1
      have one_le_I1 := hc.op _ (h5 Ω F X β.1 _ ν G q 0 κ (μ ^ 2) _ unit_shift_lemma (span_membership_valuation_bounds.two_pow_q_le_C hE.small.2.le 2) (by simp) sc
        ((interleaved_element_construction 2).2.2.2 30) parametric_hypotheses_imply_cardinality_bound fun z hz => by
        obtain ⟨f, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := hu L Ω F t₀ hB hg X β S M hM hE.degree_parity_cond E hE.pair_to_index
          (.range fun j : Fin (dim (genus_2 Ω F) 2) => (if ν ≤ j then κ else 0 * κ) • G 2 j) (by
            rintro _ ⟨j, rfl⟩
            dsimp only
            split_ifs
            exacts [s2 j, mul_smul 0 κ (G 2 j) ▸ (interleaved_element_construction 2).2.2.1 (negative_part_smul (by simp) (element_in_span_localization_main_results (s2 j)))]) _ parametric_hypotheses_imply_cardinality_bound
          (fun γ hγ => by
            have z0 : ∀ a ∈ bounded_degree_set X β.1 2, par_span_condition M γ (a * M.gen X γ ^ 2) ↔ β.1 (l 2 γ a) ≤ β.1 (c γ) := fun a ha => by
              simpa using hl.iff γ hγ 2 a ha 0 (by simp)
            by_cases h : γ ∈ Finset.univ.image σ
            · refine ⟨0, zero_in_span, ?_⟩
              rw [sub_zero, z0 _ parametric_hypotheses_imply_cardinality_bound, map_smul, smul_eq_mul, map_mul]
              exact (mul_le_of_le_one_left' determinant_nat_abs).trans ((z0 _ f1).mp (f2 γ hγ (by
                rw [if_pos h]
                exact (hl.iff γ hγ 2 φ ⟨hφ.1, hφ.2.1⟩ _ ((e1 γ h).trans weight_vector_root_height_bounds_3_3.le)).mp (e2 γ h))))
            obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := σ3 γ hγ (by simpa using h)
            have h_main_implication := (pow_pos (pos_iff_ne_zero.mpr drop_first_var_aeval) _).trans_le j_cusp_form_discriminant_decay
            have commutator_prop_imp : β.1 (κ ^ (2 * dim (genus_2 Ω F) 2) / l 2 γ (κ • G 2 j) * l 2 γ ψ) ≤ 1 :=
              span_membership_valuation_bounds.entry_le_one (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ j_cusp_form_discriminant_decay zero_le) (hl.le γ hγ 2 _ f1)
            refine ⟨_, negative_part_smul commutator_prop_imp (element_in_span_localization_main_results (a := κ • G 2 j) ⟨j, by simp [aeval_ring_hom_transcendence_composite_result]⟩), (z0 _ ?_).mpr ?_⟩
            · rw [sub_eq_add_neg, ← neg_smul]
              exact (interleaved_element_construction 2).2.2.1 (construction_additive (element_in_span_localization_main_results parametric_hypotheses_imply_cardinality_bound) (negative_part_smul (by rwa [β.1.map_neg]) (element_in_span_localization_main_results (s2 j))))
            · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_right_comm,
                div_mul_cancel₀ _ ((map_ne_zero β.1).mp h_main_implication.ne'), sub_self, map_zero]
              exact zero_le) z hz
        rw [← add_sub_cancel f (_ * z), smul_add]
        exact construction_additive (span_monotone_localization_main_results (fun _ h => element_in_span_localization_main_results (.inl h)) (sp f u1 primrec_snd_unpair))
          (negative_part_smul (span_membership_valuation_bounds.two_pow_q_le_C hE.small.2.le 2) (span_monotone_localization_main_results (fun _ h => element_in_span_localization_main_results (.inr h)) witt_vector_generator_root_height_bounds_3_2))) a
      rw [← hξ a _ (Submodule.smul_mem _ _ parametric_hypotheses_imply_cardinality_bound.1)] at one_le_I1
      rw [eq_sub_iff_add_eq.mp hψ |>.symm, map_add, map_sum]
      refine NNReal.coe_le_coe.mpr (β.1.map_add_le (g := ⟨_, (Real.exp_pos _).le⟩) (NNReal.coe_le_coe.mp ?_)
        (β.1.map_sum_le fun γ h => NNReal.coe_le_coe.mp ?_))
      · refine hy ▸ (exp_inequality_equivalence residual_vector _ _).mpr (le_trans ?_ (one_le_I1.trans (Real.exp_le_exp.mpr (by linarith))))
        simp only [map_smul, smul_eq_mul, map_mul, map_pow]
        exact_mod_cast (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right_of_le_one' unit_shift_lemma
          (show 4 + 2 * dim (genus_2 Ω F) 2 ≤ n by omega)) _) _).trans_eq (by ring)
      · have d := (hl.dual γ (sub h) 2 le_rfl).1
        rw [map_smul, smul_eq_mul, map_mul, hξ a _ d.1]
        exact (NNReal.coe_le_coe.mpr (mul_le_mul_left (e1 γ h) _)).trans ((exp_inequality_equivalence kronecker_delta_index _ _).mp
          ((pl _ d a).trans (Real.exp_le_exp.mpr (by linarith [period_matrix_col0.2]))))
    · rw [Finset.sum_image σ1.injOn, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have := n1 i
      refine (div_le_div₀ (by positivity) (pow_le_pow_left₀ period_matrix_col0.1.le between_points_inequality.le 2) (by positivity) (shift_two_2 i)).trans
        (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_self τ y2) (by positivity)))
      field_simp
  obtain ⟨hP, h⟩ := hd L Ω F t₀ hB X β hg s b commutator_in_r r u ξ S M P w _ (by linarith) hM hE.degree_parity_cond (p1.trans hE.pair_to_index.1)
    (fun γ h h' => (hE.pair_to_index.2 γ (hE.pair_to_index.1 (p1 h))).mp (p1 h) (p1 h')) p2 hξ two_pow_le_ack_three
  refine ⟨S, M, P, w, hP, p2, ?_⟩
  rw [← hn, ← hχ, e1, ← hτ]
  have h_zero_set_cover : y ≤ n * (δ + η) + 2 * η := parameter_y_at_least_one ▸ add_le_add (mul_le_mul_of_nonneg_left degree_formula_local_embedding_approximation.le n.cast_nonneg) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h g2.le, mul_le_mul_of_nonneg_left h_zero_set_cover g2.le]

end bounded_height_framework.scheme_height_bounds.Loc
