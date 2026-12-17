import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem x_positive_main_estimates_and_descent (hU : L.lifting_hypotheses) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  linarith [hU.size.2.2.2]

private theorem lam_J_eventually_bounded_below (hU : L.lifting_hypotheses) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.U_at_least_100.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := x_positive_main_estimates_and_descent hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem nonneg_main_estimates_and_descent_3 (hU : L.lifting_hypotheses) : 0 ≤ L.lift_scale_factor := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [lam_J_eventually_bounded_below hU])) (Nat.cast_nonneg _)

private theorem lift_verification_with_data (hU : L.lifting_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_det_norm_lower_bound : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.base_change_data z a (L.S.κ * D + k' * L.lift_scale_factor) k := by
  refine ⟨hcard, h_det_norm_lower_bound, ha, ?_, hk⟩
  have lower_bound_u : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  have left_kernel_of_one_minus_eps := lam_J_eventually_bounded_below hU
  have h_nonneg_expression : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have k_in_u : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_nonneg_expression h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.lift_scale_factor ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
    have u_pos_at_places : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ k_in_u u_pos_at_places.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
  nlinarith [mul_le_mul_of_nonneg_left lower_bound_u hl]

private theorem order_sum_bound (order : monomial_ordering_and_counting) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (index_indicator (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem lift_trivially_holds (P : A.e7_structure) : cone_relation P (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) := by
  unfold cone_relation matrix_factorization_of_submodule
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem single_index_identity (j : Fin n) :
    index_indicator (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [index_indicator]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [index_indicator, h', h]

private theorem base_case_k_equals_1 (basic : lift_axioms) (h_closure_props : lift_closure_properties) (hU : L.lifting_hypotheses)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.adelic_transcendence_setup (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_closure_props L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (fun _ => 0) 0 0).1
        lift_trivially_holds
    exact ((h_closure_props L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := x_positive_main_estimates_and_descent hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← single_index_identity] at hl
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := nonneg_main_estimates_and_descent_3 hU
    push_cast
    linarith

private theorem base_case_k_equals_2 (basic : lift_axioms) (h_closure_props : lift_closure_properties) (hU : L.lifting_hypotheses)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hδ : δ ≠ 0)
    (nonvanishing_log_representation : local_height_weight δ ≤ L.J) :
    L.adelic_transcendence_setup (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := base_case_k_equals_1 basic h_closure_props hU hB m hm
  have hx := x_positive_main_estimates_and_descent hU
  have differentiability_of_matrix_determinant : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_closure_props L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [differentiability_of_matrix_determinant]; exact hδ) (by rw [differentiability_of_matrix_determinant]; exact nonvanishing_log_representation)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem main_result_main_estimates_and_descent_4 : condition_c_main_estimates_and_descent := by
  intro house basic extend_differentiable_off_finite_set order sieve_swap_invariance power_param h_closure_props A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_r_bound_le_qy h_bound_plus_kappa hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := x_positive_main_estimates_and_descent hU
  have left_kernel_of_one_minus_eps := lam_J_eventually_bounded_below hU
  have log_height_nonneg_2 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_r_bound_le_qy
  have nonvanishing_log_representation : local_height_weight δ ≤ L.J := (house δ δ).2.1.trans hlh
  have fiber_count_indexed := hR.finsupp_of_tuple
  have hW := base_case_k_equals_2 basic h_closure_props hU hB (by omega) m hmn δ hδ nonvanishing_log_representation
  have h_det_norm_lower_bound : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.tower_one_lower_bound l
    · change L.x ≤ 3 * L.x
      linarith
  have h_card_embeddings : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_elim_le_n : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_sum_eq_zero_3 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_theta_param : L.base_change_data (Sum.elim z fun _ : Unit => 3 * L.x) (index_indicator (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.lift_scale_factor) (c + 2) :=
    lift_verification_with_data hU _ _ _ _ _ (by omega) h_det_norm_lower_bound (order_sum_bound order _ h_elim_le_n (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have base_sieve_def := ((h_closure_props L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_theta_param hW
  have alg_hom_result : L.row_op_closed_property (Sum.elim z fun _ : Unit => 3 * L.x) (sum_elim_weight w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine sieve_swap_invariance L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, spectrum_map_composition, zmod_two_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact spectrum_map_composition l
    · rw [zmod_two_2 β]
      simp
  have sieve_card_bound : L.parameter_constraints_main_result_estimates (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_card_embeddings, h_det_norm_lower_bound, h_elim_le_n, h_sum_eq_zero_3, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := power_param L hU (Sum.elim z fun _ : Unit => 3 * L.x) (sum_elim_weight w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) sieve_card_bound hm1 alg_hom_result
    h_r_bound_le_qy h_bound_plus_kappa base_sieve_def
  have hrows : (sum_elim_weight w fun _ _ : Unit => δ) =
      Sum.elim (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at hg
  rw [hrows] at hg
  have differentiability_of_matrix_determinant : (Matrix.of fun b b' : Unit => four_point_cayley_matrix (fun b => sum_elim_weight w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, four_point_cayley_matrix, Fintype.sum_sum_type, sum_elim_weight]
  have theta_series_eq :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_main_bound := lift_verification_with_data hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (index_indicator (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_det_norm_lower_bound
    (order_sum_bound order _ (fun β => h_elim_le_n _) theta_series_eq) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := extend_differentiable_off_finite_set L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inr b))
    (index_indicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_main_bound (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [four_point_cayley_matrix, Fintype.sum_sum_type, sum_elim_weight])
    (by rw [differentiability_of_matrix_determinant]; exact hδ)
    (by rw [differentiability_of_matrix_determinant]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      index_indicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = index_indicator (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [index_indicator]
    · simp [index_indicator, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.adelic_transcendence_setup (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := nonneg_main_estimates_and_descent_3 hU
    push_cast
    linarith
  have h_update_col : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_sum_update_le : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_closure_props L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [four_point_cayley_matrix, Fintype.sum_sum_type, sum_elim_weight]) h_det_norm_lower_bound (by omega) h_update_col
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
