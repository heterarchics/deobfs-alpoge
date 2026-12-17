import Proofs.braid_monodromy_axioms
import Proofs.perm_mul_aut_equivalence
import Proofs.right_half_plane_angle

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open Order group_cocycle_and_valuation_axioms Complex right_half_plane_rotation perm_mul_aut_equiv

variable {d : ℕ}

private theorem lex_order_iff_halfplane (a b : ℂ) : toLex (a.re, a.im) < toLex (b.re, b.im) ↔ right_half_plane (b - a) := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [right_half_plane, sub_re, sub_im, sub_pos, sub_eq_zero]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩

private theorem perm_eq_of_order_preserving {σ τ : Perm (Fin d)} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  have hm : StrictMono (σ * τ⁻¹ : Perm (Fin d)) := fun a b hab => by
    have := (h (τ⁻¹ a) (τ⁻¹ b)).2 (by simpa using hab)
    simpa [Perm.mul_apply] using this
  have h1 : ∀ i, (σ * τ⁻¹ : Perm (Fin d)) i = i := fun i => by
    have e := congrArg (fun e : Fin d ≃o Fin d => e i)
      (Subsingleton.elim (StrictMono.orderIsoOfSurjective _ hm (Equiv.surjective _)) (OrderIso.refl _))
    simpa using e
  ext i
  have := h1 (τ i)
  simp [Perm.mul_apply] at this
  rw [this]

private theorem poly_roots_permutation {u v : Fin d → ℂ} (frame_derivative_formula : Function.Injective v)
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) : ∃ σ : Perm (Fin d), ∀ i, u (σ i) = v i := by
  have hm : ∀ w : Fin d → ℂ, (∏ i, (X - C (w i))).roots = Finset.univ.val.map w := fun w => by
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (w i)) = (fun a => X - C a) ∘ w from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots := congrArg Polynomial.roots h
  rw [hm, hm] at hroots
  have hex : ∀ i, ∃ j, u j = v i := fun i => by
    have : v i ∈ Finset.univ.val.map u := hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose s hs using hex
  have hinj : Function.Injective s := fun i j hij => frame_derivative_formula (by rw [← hs i, ← hs j, hij])
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun i => hs i⟩

theorem main_result_monodromy_column_factorization : monodromy_column_factorization := by
  intro d R x col c m g hx hcol hc hsep linear_term_eq hg
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, hf2⟩ := hg
  set y := R.y (x 0) with hy
  set z : ℝ → Fin d → ℂ := fun θ i => c i + exp (m * θ * I) * (y i - c i) with hz
  have h_y_injective : Function.Injective y := fun i j hij => (R.sorted (x 0)).injective (by simp only [← hy, hij])
  have col_diff_formula : ∀ θ i j, col i = col j → z θ j - z θ i = exp (((m : ℝ) * θ : ℝ) * I) * (y j - y i) := by
    intro θ i j hij
    simp only [hz, hc i j hij]
    push_cast
    ring
  have h_col_re_lt : ∀ θ i j, col i < col j → (z θ i).re < (z θ j).re := by
    intro θ i j hij
    have hn : ∀ k, ‖exp (m * θ * I) * (y k - c k)‖ = ‖y k - c k‖ := fun k => by
      rw [norm_mul, show (m : ℂ) * θ * I = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    have hi := (re_le_norm (exp (m * θ * I) * (y i - c i)))
    have hj := (abs_le.1 (abs_re_le_norm (exp (m * θ * I) * (y j - c j)))).1
    rw [hn] at hi hj
    have := hsep i j hij
    simp only [hz, add_re]
    linarith
  have h_z_injective : ∀ θ, Function.Injective (z θ) := by
    intro θ i j hij
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd (congrArg re hij) (h_col_re_lt θ i j h).ne
    · have := col_diff_formula θ i j h
      rw [hij, sub_self, eq_comm, mul_eq_zero] at this
      rcases this with h' | h'
      · exact absurd h' (exp_ne_zero _)
      · exact (h_y_injective (sub_eq_zero.1 h')).symm
    · exact absurd (congrArg re hij) (h_col_re_lt θ j i h).ne'
  have hσ : ∀ θ, ∃ σ : Perm (Fin d), ∀ i, R.y (x θ) (σ i) = z θ i := fun θ =>
    poly_roots_permutation (h_z_injective θ) ((R.prod (x θ)).symm.trans (linear_term_eq θ))
  choose σ hσ using hσ
  have hlt : ∀ θ i j, σ θ i < σ θ j ↔ right_half_plane (z θ j - z θ i) := by
    intro θ i j
    rw [← (R.sorted (x θ)).lt_iff_lt, hσ, hσ, lex_order_iff_halfplane]
  choose L hL using fun π : Perm (Fin d) => exists_mul_aut_equiv_instance π
  have complexification_tensor_lift : L 1 = 1 := mul_aut_unique_from_perm (hL 1) identity_perm_satisfies_relation
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have coeff_complex_height_bound : ∀ i, Continuous fun θ : ℝ => z θ i := fun i => by
    simp only [hz]
    fun_prop
  have hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') = L (σ θ' * (σ θ)⁻¹) := by
    intro θ
    have box_extension_bound : ∀ i, Tendsto (fun θ' => R.y (x θ') (R.π (x θ) (x θ') (σ θ i))) (𝓝 θ) (𝓝 (z θ i)) :=
      fun i => by
        rw [← hσ θ i]
        exact (R.of_target (x θ) (σ θ i)).comp (hx.tendsto θ)
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ θ' in 𝓝 θ, ∀ i j, i ≠ j → R.y (x θ') (R.π (x θ) (x θ') (σ θ i)) ≠ z θ' j := by
      simp only [eventually_all]
      intro i j hij
      exact ((box_extension_bound i).prodMk_nhds ((coeff_complex_height_bound j).tendsto θ)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ((h_z_injective θ).ne hij))
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with θ' h
    have hπ : R.π (x θ) (x θ') = σ θ' * (σ θ)⁻¹ := by
      refine Equiv.ext fun p => ?_
      obtain ⟨i, rfl⟩ := (σ θ).surjective p
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      by_contra kernel_nonzero
      obtain ⟨j, hj⟩ := (σ θ').surjective (R.π (x θ) (x θ') (σ θ i))
      have hji : j ≠ i := fun e => kernel_nonzero (by rw [← hj, e])
      exact h i j (Ne.symm hji) (by rw [← hj, hσ])
    rw [mul_aut_unique_from_perm (R.lift (x θ) (x θ')) (hL _), hπ]
  have hpos : ∀ θ i j, col i < col j → right_half_plane (z θ j - z θ i) := fun θ i j h =>
    Or.inl (by rw [sub_re, sub_pos]; exact h_col_re_lt θ i j h)
  have hneg : ∀ θ i j, col i < col j → ¬right_half_plane (z θ i - z θ j) := fun θ i j h => by
    have := h_col_re_lt θ i j h
    rintro (h' | ⟨h', -⟩) <;> rw [sub_re] at h' <;> linarith
  have h_lift_preserves_pair : ∀ θ i j, ∀ᶠ θ' in 𝓝[≤] θ, (right_half_plane (z θ' j - z θ' i) ↔ right_half_plane (z θ j - z θ i)) := by
    intro θ i j
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact Eventually.of_forall fun θ' => iff_of_true (hpos θ' i j h) (hpos θ i j h)
    · have ht : Tendsto (fun θ' : ℝ => (m : ℝ) * θ') (𝓝[≤] θ) (𝓝[≤] ((m : ℝ) * θ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.mul continuous_id).tendsto θ).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun θ' h_theta_2 => mul_le_mul_of_nonneg_left h_theta_2 hm0)
      filter_upwards [ht.eventually (half_plane_locally_constant (y j - y i) (m * θ))] with θ' h'
      rw [col_diff_formula θ' i j h, col_diff_formula θ i j h]
      exact h'
    · exact Eventually.of_forall fun θ' => iff_of_false (hneg θ' j i h) (hneg θ j i h)
  have hleft : ∀ θ, ∀ᶠ θ' in 𝓝[≤] θ, σ θ' = σ θ := by
    intro θ
    have : ∀ᶠ θ' in 𝓝[≤] θ, ∀ i j, (right_half_plane (z θ' j - z θ' i) ↔ right_half_plane (z θ j - z θ i)) := by
      simp only [eventually_all]
      exact h_lift_preserves_pair θ
    filter_upwards [this] with θ' h
    exact perm_eq_of_order_preserving fun i j => by rw [hlt, hlt, h]
  have angle_difference_bound : ∀ lattice_height_bound_2 θ₁ θ₂, lattice_height_bound_2 ≤ θ₁ → θ₁ ≤ θ₂ → (m : ℝ) * (θ₂ - lattice_height_bound_2) ≤ Real.pi →
      order_reversing_compatible (σ θ₁ * (σ lattice_height_bound_2)⁻¹) (σ θ₂ * (σ θ₁)⁻¹) := by
    intro lattice_height_bound_2 θ₁ θ₂ height_zero_one_bound h12 hpi p q hpq hqp
    obtain ⟨i, rfl⟩ := (σ lattice_height_bound_2).surjective p
    obtain ⟨j, rfl⟩ := (σ lattice_height_bound_2).surjective q
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
    rw [hlt] at hpq hqp ⊢
    rcases lt_trichotomy (col i) (col j) with h | h | h
    · exact absurd hqp (hneg θ₁ i j h)
    · have frame_derivative_formula : y j - y i ≠ 0 := by
        intro h0
        have e : i = j := h_y_injective (sub_eq_zero.1 h0).symm
        subst e
        simp [right_half_plane] at hpq
      have kernel_nonzero : ∀ t : ℝ, exp ((t : ℂ) * I) * (y j - y i) ≠ 0 := fun t => mul_ne_zero (exp_ne_zero _) frame_derivative_formula
      rw [col_diff_formula lattice_height_bound_2 i j h] at hpq
      rw [← neg_sub, col_diff_formula θ₁ i j h, negate_right_half_plane (kernel_nonzero _)] at hqp
      rw [← neg_sub, col_diff_formula θ₂ i j h, negate_right_half_plane (kernel_nonzero _)]
      have hc' : (m : ℝ) * θ₂ ≤ m * lattice_height_bound_2 + Real.pi := by rw [mul_sub] at hpi; linarith
      exact half_plane_monotone_transition frame_derivative_formula (mul_le_mul_of_nonneg_left height_zero_one_bound hm0)
        (mul_le_mul_of_nonneg_left h12 hm0) hc' hpq hqp
    · exact hpos θ₂ j i h
  have hint : ∀ lattice_height_bound_2 θ₂, lattice_height_bound_2 ≤ θ₂ → (m : ℝ) * (θ₂ - lattice_height_bound_2) ≤ Real.pi → f θ₂ = L (σ θ₂ * (σ lattice_height_bound_2)⁻¹) * f lattice_height_bound_2 := by
    intro lattice_height_bound_2 θ₂ h_height_bound_21 hpi
    let _ : TopologicalSpace (MulAut (involution_group d)) := ⊥
    have : DiscreteTopology (MulAut (involution_group d)) := ⟨rfl⟩
    set G : ℝ → MulAut (involution_group d) := fun θ => (L (σ θ * (σ lattice_height_bound_2)⁻¹))⁻¹ * f θ with hG
    have hloc : ∀ p ∈ Icc lattice_height_bound_2 θ₂, ∀ᶠ p' in 𝓝[Icc lattice_height_bound_2 θ₂] p, G p' = G p := by
      intro p hp
      have hl := hleft p
      rw [eventually_nhdsWithin_iff] at hl
      filter_upwards [nhdsWithin_le_nhds (hf p), nhdsWithin_le_nhds (hK p), nhdsWithin_le_nhds hl,
        self_mem_nhdsWithin] with p' h1 h2 h3 h4
      rw [h2] at h1
      simp only [hG, h1]
      rcases le_total p' p with h | h
      · rw [h3 h, mul_inv_cancel, complexification_tensor_lift, one_mul]
      · have hle : (m : ℝ) * (p' - lattice_height_bound_2) ≤ Real.pi :=
          (mul_le_mul_of_nonneg_left (sub_le_sub_right h4.2 _) hm0).trans hpi
        have bound_add_diophantine_approximation_bounds_7 := angle_difference_bound lattice_height_bound_2 p p' hp.1 h hle
        have e : σ p' * (σ lattice_height_bound_2)⁻¹ = σ p' * (σ p)⁻¹ * (σ p * (σ lattice_height_bound_2)⁻¹) := by group
        rw [e, mul_aut_unique_from_perm (hL _) (mul_aut_mul_compatibility (hL _) (hL _) bound_add_diophantine_approximation_bounds_7)]
        group
    have hcont : ContinuousOn G (Icc lattice_height_bound_2 θ₂) := fun p hp => by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact hloc p hp
    have := isPreconnected_Icc.constant hcont ⟨le_rfl, h_height_bound_21⟩ ⟨h_height_bound_21, le_rfl⟩
    simp only [hG, mul_inv_cancel, complexification_tensor_lift, inv_one, one_mul] at this
    rw [this, mul_inv_cancel_left]
  have norm_nonneg_z : ∀ θ, m = 0 → z θ = y := fun θ hm => by
    funext i
    simp [hz, hm]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hσ1 : ∀ θ, σ θ = 1 := by
      have h0 : σ 0 = 1 := Equiv.ext fun i => h_y_injective ((hσ 0 i).trans (by simp [norm_nonneg_z 0 hm]))
      intro θ
      rw [← h0]
      exact perm_eq_of_order_preserving fun i j => by rw [hlt, hlt, norm_nonneg_z θ hm, norm_nonneg_z 0 hm]
    have e := hint 0 (2 * Real.pi) (by positivity) (by simp [hm]; positivity)
    rw [hσ1, hσ1, mul_inv_cancel, complexification_tensor_lift, rational_in_zmultiples_implies_zero, one_mul, hf2] at e
    subst e
    intro i
    simp [hm]
  have h_abs_m_eq : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h_pos_expr_2 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  set h := Real.pi / m with hh
  have h_house_bound_m : (m : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have h_sigma_exists_2 : σ 0 = 1 := Equiv.ext fun i => h_y_injective ((hσ 0 i).trans (by simp [hz]))
  have hper : ∀ θ, σ (θ + (h + h)) = σ θ := by
    intro θ
    have h_z_pow_eq : z (θ + (h + h)) = z θ := by
      funext i
      have he : (m : ℂ) * ((θ + (h + h) : ℝ) : ℂ) * I = m * θ * I + 2 * Real.pi * I := by
        have : ((m : ℝ) * (θ + (h + h)) : ℝ) = m * θ + 2 * Real.pi := by rw [mul_add, ← two_mul, mul_left_comm, h_house_bound_m]
        have := congrArg (fun r : ℝ => (r : ℂ) * I) this
        push_cast at this ⊢
        linear_combination this
      simp only [hz, he, exp_add, exp_two_pi_mul_I, mul_one]
    exact perm_eq_of_order_preserving fun i j => by rw [hlt, hlt, h_z_pow_eq]
  have hR1 : ∀ i j, col i < col j → σ h i < σ h j := fun i j hij => (hlt h i j).2 (hpos h i j hij)
  have valuation_compat : ∀ i j, col i = col j → i < j → σ h j < σ h i := by
    intro i j hij hij'
    rw [hlt, col_diff_formula _ j i hij.symm, h_house_bound_m, exp_pi_mul_I, neg_one_mul, neg_sub]
    exact (lex_order_iff_halfplane _ _).1 (R.sorted (x 0) hij')
  have hk : ∀ k : ℕ, σ (k * (h + h)) = 1 ∧ σ (k * (h + h) + h) = σ h := by
    intro k
    induction k with
    | zero => simp [h_sigma_exists_2]
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + (h + h) := by push_cast; ring
      refine ⟨by rw [e, hper, ih.1], ?_⟩
      rw [e, show k * (h + h) + (h + h) + h = k * (h + h) + h + (h + h) by ring, hper, ih.2]
  have finrank_pos_6 : ∀ k : ℕ, f (k * (h + h)) = (L (σ h)⁻¹ * L (σ h)) ^ k := by
    intro k
    induction k with
    | zero => simp [rational_in_zmultiples_implies_zero]
    | succ k ih =>
      have h_nonneg_4 : 0 ≤ h := by positivity
      have e : ((k + 1 : ℕ) : ℝ) * (h + h) = k * (h + h) + h + h := by push_cast; ring
      have h1 := hint (k * (h + h)) (k * (h + h) + h) (by linarith) (by rw [add_sub_cancel_left, h_house_bound_m])
      have h2 := hint (k * (h + h) + h) (k * (h + h) + h + h) (by linarith)
        (by rw [add_sub_cancel_left, h_house_bound_m])
      rw [e, h2, h1, ih, (hk k).1, (hk k).2, show k * (h + h) + h + h = ((k + 1 : ℕ) : ℝ) * (h + h) by
        push_cast; ring, (hk (k + 1)).1, one_mul, inv_one, mul_one, pow_succ', mul_assoc]
  have e2 : 2 * Real.pi = (m : ℕ) * (h + h) := by rw [← two_mul, mul_left_comm, h_house_bound_m]
  rw [← hf2, e2, finrank_pos_6]
  exact power_conjugation_bound_instance hcol hR1 valuation_compat (hL _) (hL _) m

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
