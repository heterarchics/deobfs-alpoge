import Proofs.admissible_action_growth
import Proofs.poincare_series_coequivariance
import Proofs.torus_norm_determinant
import Proofs.modular_form_growth_2
import Proofs.orbit_separation_action
set_option autoImplicit false
namespace automorphic_forms_lie_algebra.operator_norm_growth_bounds
open Matrix Complex Set Filter automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.integer_matrix_properties automorphic_forms.prop_canonical_bound automorphic_forms.m_def_14
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie fin_g_coproduct multiplicative_action_instance h_omega_set symm_implies cast_to_complex neg_j_times_tau toR omega_is_good)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {ν : triplet_structure g → ℝ} {τ : triplet_structure g}

theorem lam_ge_1 (τ : triplet_structure g) : 1 ≤ trace_norm_weight τ := le_add_of_nonneg_right (trace_transpose_mul_nonneg _)
theorem matrix_entry_bound_operator_norm_growth_bounds (τ : triplet_structure g) (p q : fin_g_coproduct g) : |cast_to_complex τ p q| ≤ trace_norm_weight τ := by
  have := Finset.single_le_sum (f := fun x : fin_g_coproduct g × fin_g_coproduct g => cast_to_complex τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [trace_norm_weight, trace_via_single_entries, ← sq_abs] at *
  nlinarith [sq_nonneg (|cast_to_complex τ p q| - 1), abs_nonneg (cast_to_complex τ p q)]
theorem diagonal_entry_and_inverse_bound (h : τ ∈ symm_implies g) (p : fin_g_coproduct g) : neg_j_times_tau τ p p ≤ trace_norm_weight τ ∧ (neg_j_times_tau τ)⁻¹ p p ≤ trace_norm_weight τ := by
  have e : (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [neg_j_times_tau, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (cast_to_complex _), ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (matrix_entry_bound_operator_norm_growth_bounds τ p q)
  rw [e, neg_j_times_tau]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem span_le_of_mem (δ : multiplicative_submultiplicative g) (h : τ ∈ symm_implies g) (p q : fin_g_coproduct g) : |(δ.1 p q : ℝ)| ≤ 2 * (trace_norm_weight τ * trace_norm_weight (multiplicative_action_instance δ.1 τ)) := by
  have m := is_regular_zero.group_action_preserves_subset δ h
  have b := coordinate_bound_by_quadratic_form_poincare_series_automorphic ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ m).2.2.1 (toR (omega_is_good δ.1) *ᵥ Pi.single q 1) p
  rw [(surj_mulvec_preserves_pairing δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (neg_j_times_tau τ), col_apply,
    show (toR (omega_is_good δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, omega_is_good]] at b
  nlinarith [(diagonal_entry_and_inverse_bound h q).1, (diagonal_entry_and_inverse_bound m p).2, lam_ge_1 τ, lam_ge_1 (multiplicative_action_instance δ.1 τ)]
theorem trace_bound_entries (h : τ ∈ symm_implies g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * trace_norm_weight τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ trace_norm_weight τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (matrix_entry_bound_operator_norm_growth_bounds τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * trace_norm_weight τ := fun i k => by
    have b := coordinate_bound_by_quadratic_form_poincare_series_automorphic hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (trace_norm_weight τ * (2 * trace_norm_weight τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (trace_norm_weight τ * (2 * trace_norm_weight τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (matrix_entry_bound_operator_norm_growth_bounds τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (lam_ge_1 τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [lam_ge_1 τ]))
theorem map_complement {h : triplet_structure g → ℂ} (hh : h ∈ tempered_analytic_functions 𝔥) (h0 : h τ ≠ 0) {T : Set (triplet_structure g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ tempered_analytic_functions 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) l_fixes_vector_c, fun x u => mul_eq_zero_of_right _ (bracket_mul_vec_commute_phi x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (bracket_c_a_zero x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [trace_bound_entries u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (lam_ge_1 x))]

theorem size (d : quaternion_structure 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ h_omega_set 𝔥,
    (trace_norm_weight x * trace_norm_weight (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, proper_subgroup_existence, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ h_omega_set 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : multiplicative_submultiplicative g, ∀ x ∈ h_omega_set 𝔥, a γ x = multiplicative_action_instance δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ h_omega_set 𝔥, trace_norm_weight (a β x) ≤ C * trace_norm_weight x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (iterate_subset_prev ψ).imp fun C h x u => by rw [trace_norm_weight, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : fin_g_coproduct g × fin_g_coproduct g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summable_power_decay (fun γ (i : Option (fin_g_coproduct g × fin_g_coproduct g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have g_inverse_lipschitz : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have eventually_property_c_at_top : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← g_inverse_lipschitz, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [eventually_property_c_at_top, hs γ', e2])))
    (fun γ => 1 + ∑ p : fin_g_coproduct g × fin_g_coproduct g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : fin_g_coproduct g × fin_g_coproduct g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := lam_ge_1 x
  have p2 := lam_ge_1 (a γ x)
  have two_pow_le_ack_three := r γ
  have pow_four_le_two_pow := Finset.sum_le_card_nsmul Finset.univ (fun p : fin_g_coproduct g × fin_g_coproduct g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * trace_norm_weight x * trace_norm_weight (a γ x))) fun p _ => (span_le_of_mem (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at pow_four_le_two_pow
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem rational_num_bound (d : quaternion_structure 𝔥 a j ν) (Γ : Subgroup G) :
    automorphic_data_axioms (h_omega_set 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) trace_norm_weight := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, lam_ge_1 x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.teichm_ller_lift γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem analytic_implies_invariance_instance : separation_implies_main_condition := by
  intro differentiable_implies_analytic_opaque g 𝔥 G _ a j ν d Γ W
  have K := rational_num_bound d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := hν x v
    have card_le_two_pow_T := one_le_pow₀ (n := n * k) (lam_ge_1 x)
    have block_matrix_assembly : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le k_leq_R_bound)
      (pow_nonneg (zero_le_one.trans (lam_ge_1 x)) _)) bound_iterated.le
    have le_two_pow_T := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) k_leq_R_bound)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * trace_norm_weight x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := separation_property_iff.1 h
  refine separation_property_iff.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := map_complement bound_iterated k_leq_R_bound (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, matrix_right_inverse, ⟨B, matrix_left_inverse⟩, unit_shift_lemma⟩ := ((K.spectrum_ncard f2 u l_fixes_vector_c fun γ v v' => bracket_c_a_zero _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.bounded_on f2).and (K.real_quadratic_operator f2))).exists
  have ad : matrix_quadratic_form_bounds.good_sequence_properties 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (differentiable_implies_analytic_opaque g 𝔥 x ad).2 Γ (twisted_coeval_term (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.measure_m_equals_opaque_constant k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, matrix_right_inverse, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.jet_implies γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.jet_implies γ).1.pow k).inv fun y t => pow_ne_zero _ (K.nonvanishing_of_jacobian γ t))
  · obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := unit_shift_lemma R
    refine ⟨_, w_of_EE_identity.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have abs_le_one_cases := zero_le_one.trans (lam_ge_1 y)
    have main_result_step_three : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ abs_le_one_cases r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg abs_le_one_cases _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) main_result_step_three)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w_of_WEx_identity γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (matrix_left_inverse y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (bracket_mul_vec_commute_phi _ (card_le_two_pow_T _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end automorphic_forms_lie_algebra.operator_norm_growth_bounds
