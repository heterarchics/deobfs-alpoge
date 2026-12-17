import Proofs.p_adic_norm_denominator

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.valuation_filtration_and_conjugate_bounds
open Matrix Finset galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction
open E (vector_field_and_frame_conditions)
open W (integrality_conditions_main)

section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem valuation_rank_monotone {ι κ : Type} {A : Matrix ι κ K} (h : lifting_condition_integrality_embedding_bounded v r A) (l : r ≤ r') : lifting_condition_integrality_embedding_bounded v r' A := fun i j => (h i j).trans l
theorem valuation_rank_negation {ι κ : Type} {A : Matrix ι κ K} (h : lifting_condition_integrality_embedding_bounded v r A) : lifting_condition_integrality_embedding_bounded v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem integer_matrix_valuation_rank_one {ι κ : Type} (A : Matrix ι κ ℤ) : lifting_condition_integrality_embedding_bounded v 1 (matrix_int_cast K A) := fun _ _ =>
  v.le_add_dup.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem group_membership_valuation_characterization (p : 0 ≤ r) : g ∈ bounded_kernel_set L v r ↔ g ∈ G L K ∧ shift_le_out v 1 g ∧ lifting_condition_integrality_embedding_bounded v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change lifting_condition_integrality_embedding_bounded v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact valuation_rank_negation (one_mul r ▸ b.2.mul c one_pos.le p)
theorem filtration_monotone_in_rank (p : 0 ≤ r) (l : r ≤ r') : bounded_kernel_set L v r ≤ bounded_kernel_set L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (group_membership_valuation_characterization p).1 h; (group_membership_valuation_characterization (p.trans l)).2 ⟨a, b, valuation_rank_monotone c l⟩
theorem mul_closed_in (h : shift_le_out v r g) (h' : shift_le_out v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : shift_le_out v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem conjugate_in_level_set (hg : g ∈ G L K) (h : shift_le_out v b g) (m : k ∈ bounded_kernel_set L v r) (index_three : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ bounded_kernel_set L v (b * r * b) := by
  have f : ∀ k ∈ bounded_kernel_set L v r, lifting_condition_integrality_embedding_bounded v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((group_membership_valuation_characterization p).1 m).2.2 index_three p).mul h.1 (mul_nonneg index_three p) index_three
  have f' : ∀ k ∈ bounded_kernel_set L v r, lifting_condition_integrality_embedding_bounded v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (valuation_rank_monotone (f k m) l).add identity_matrix_degree_zero
  exact (group_membership_valuation_characterization (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem fourteen_over_lo_bound {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {δ w : algebraic_group_decomposition D.n} (g : local_data_structure_weight_decomposition_proximity D M δ w) (l : e7_structure) {k η : degree_bound_transfer D.n l} (hk : k ∈ g.P l)
    (h : η ∈ bounded_kernel_set D.L (p_adic_val l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).tag_of
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := (group_membership_valuation_characterization (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (height_one_inv_le_two l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, p_adic_norm_formula l g.pos.2.1]; field_simp
  exact b (e ▸ conjugate_in_level_set (mul_mem matrix_right_inverse c) (mul_closed_in matrix_left_inverse d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (height_one_inv_le_two l).le)))
section
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
theorem eq_of_map_f_eq {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : sq_matrix D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [transfer_data_structure_weight_decomposition_proximity.ext, matrix_int_cast, Matrix.sum_apply, mul_apply]
theorem ext_preserves_valuation_rank {K : Type} [Field K] {v : Val K} {r : ℝ} {k : sq_matrix D.n K} (h : lifting_condition_integrality_embedding_bounded v r k) (p : 0 ≤ r) : lifting_condition_integrality_embedding_bounded v r (b.ext K k) := fun i j => by
  rw [transfer_data_structure_weight_decomposition_proximity.ext, Matrix.sum_apply]
  exact sum_bounded_by _ p fun a _ => by simpa using ((integer_matrix_valuation_rank_one _).mul h one_pos.le p).mul (integer_matrix_valuation_rank_one (b.X a)) (by simpa) one_pos.le i j
theorem group_hom_preserves_filtration {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ bounded_kernel_set D.L v r) : (Φ k).1 ∈ bounded_kernel_set D₁.L v r := by
  obtain ⟨-, a, c⟩ := (group_membership_valuation_characterization p).1 m
  refine (group_membership_valuation_characterization p).2 ⟨(Φ k).2, ⟨h k ▸ ext_preserves_valuation_rank b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact ext_preserves_valuation_rank b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : sq_matrix D₁.n K) = b.ext K 1 from this, transfer_data_structure_weight_decomposition_proximity.ext, transfer_data_structure_weight_decomposition_proximity.ext, ← sum_sub_distrib]
    simpa only [transfer_data_structure_weight_decomposition_proximity.ext, Matrix.mul_sub, Matrix.sub_mul] using ext_preserves_valuation_rank b c p
theorem exists_compatible_lift_valuation_filtration_and_conjugate_bounds (q_properties_instance : q_properties) (ex : algebra_extension_step) (e : ε ∈ exists_commute D.L ℂ) {g : algebraic_group_decomposition D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * matrix_int_cast ℚ b.ι = matrix_int_cast ℚ b.ι * g.1 ∧ ∀ l : e7_structure, (shifted_finsupp_construction l g₁).1 = b.ext _ (shifted_finsupp_construction l g).1 ∧ (shifted_finsupp_construction l g₁)⁻¹.1 = b.ext _ (shifted_finsupp_construction l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : e7_structure) a, (shifted_finsupp_construction l (Φ a).1).1 = b.ext _ (shifted_finsupp_construction l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (eq_of_map_f_eq b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((q_properties_instance D₁).1 _ (Φ _).2).2.2 ⟨_, b.quarter_min.2.2.1.2.2.2.1 _ y0_in_domain_X, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.quarter_min.2.2.1.2.2.2.1 _ ((((q_properties_instance D).1 g h.1).2.1.1 h).2.2.2 _ y0_in_domain_X)
    change map_to_real_x _ *ᵥ map_to_real_x _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.rat_det_mul, (hΦ _).2.1, L.rat_det_mul, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem property_R_monotone_with_params {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s}
theorem factorization_bound_at_non_special_prime (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁) {l : e7_structure} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.quarter_min.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem discriminant_n_bound (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.quarter_min.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem opaque_main_interpolation_result (lim : parametric_extension_lemma) (zmod_to_one_point : local_membership_condition_weight_decomposition_proximity_3) (finsupp_of_tuple : finite_covering_gl_condition_weight_decomposition_proximity_2) (ex : algebra_extension_step) (q_properties_instance : q_properties) (instance_algebraic_integer_cardinality_4 : divisor_function_power_bound) : global_approximation_bound := by
  intro C₃ c c₁
  obtain ⟨C₀, zmod_to_one_point⟩ := zmod_to_one_point c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, zmod_to_one_point⟩ := zmod_to_one_point C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace zmod_to_one_point := zmod_to_one_point D D' i q s τ q₁ κ
  have h_lam_eq_3 := s.determinant_nat_abs.1.fa.2.2.1
  choose Φ hΦ using fun l : e7_structure => (ex _ _ _ _ _ κ.b h_lam_eq_3).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : sq_matrix D.n ℤ, A.map Int.cast = X ∧ ∀ l : e7_structure, ∃ k, shift_le_out (p_adic_val l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - matrix_int_cast _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨identity_matrix_degree_zero, identity_matrix_degree_zero⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [matrix_int_cast]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := a l
    obtain ⟨k', k1', action_intertwines_real, h3_left⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ mul_closed_in matrix_right_inverse k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem matrix_left_inverse action_intertwines_real, ?_⟩
    rw [show (k * k').1.1 - matrix_int_cast _ (A * B) = k.1.1 * (k'.1.1 - matrix_int_cast _ B) + (k.1.1 - matrix_int_cast _ A) * matrix_int_cast _ B by
      rw [show matrix_int_cast ℚ_[l] (A * B) = matrix_int_cast _ A * matrix_int_cast _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact lifting_condition_integrality_embedding_bounded.add (by simpa only [one_mul] using matrix_right_inverse.1.mul h3_left one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using unit_shift_lemma.mul (integer_matrix_valuation_rank_one B) (norm_nonneg _) one_pos.le)
  · rintro R r2 fin24_to_fin4_integer_table γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨seq_E4_toM, unit_inverse_in_group⟩ := (((q_properties_instance D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, eta2_over_eta3_cubed⟩ := exists_compatible_lift_valuation_filtration_and_conjugate_bounds κ.b q_properties_instance ex h_lam_eq_3 seq_E4_toM
    obtain ⟨y, hy, γ, hγ, e⟩ := fin24_to_fin4_integer_table (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := a l
      obtain ⟨integer_matrix_one, total_scale, -⟩ := (group_membership_valuation_characterization (norm_nonneg _)).1 (unit_inverse_in_group l)
      have power_p_minus_one_in_closure : lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (matrix_int_cast _ A - (shifted_finsupp_construction l (parameterized_level_map γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := fourteen_over_lo_bound κ.g l (mul_mem (inv_mem matrix_left_inverse) p₀) (group_hom_preserves_filtration κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, integer_matrix_one⟩⁻¹ * k)
        ((group_membership_valuation_characterization (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ mul_closed_in ⟨total_scale.2, total_scale.1⟩ matrix_right_inverse one_pos.le one_pos.le, by
          have := total_scale.2.mul (unit_shift_lemma.add power_p_minus_one_in_closure) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, integer_matrix_one⟩).1 = shifted_finsupp_construction l γ₁ from Units.ext ((hΦ l _).1.trans (eta2_over_eta3_cubed l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem matrix_left_inverse) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (parameterized_level_map γ₀).1 = (parameterized_level_map γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ ad_scaling_real_extended h
  choose ϱ li _ using fun l : e7_structure => lim D Γ ρ l (τ.v l) ad_scaling_real_extended
  have proj_second_component : ∀ (l : e7_structure) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (bounded_kernel_set D.L (p_adic_val l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := finsupp_of_tuple _ D.L l 0 j
    have := property_R_monotone_with_params (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((group_membership_valuation_characterization (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (discriminant_n_bound κ) 2)
  classical
  have key : ∀ l : e7_structure, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := proj_second_component l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        zmod_to_one_point l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := proj_second_component l (3 * κ.M.factorization l) (by nlinarith only [factorization_bound_at_non_special_prime κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        group_hom_preserves_filtration κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have triangular_action_conditions : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, dvd_map⟩ := instance_algebraic_integer_cardinality_4 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((two_pow_q_leq_C (le_A_V_K le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.quarter_min.2.1 _) (finset_prod_dvd_of_each_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (dvd_map _ triangular_action_conditions).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (dvd_map _ triangular_action_conditions).2).trans (Nat.le_mul_of_pos_left _ κ.b.quarter_min.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, triangular_action_conditions.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((group_membership_valuation_characterization (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨identity_matrix_degree_zero, identity_matrix_degree_zero⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, p_adic_norm_formula l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact identity_matrix_degree_zero.add (valuation_rank_negation (integer_matrix_valuation_rank_one _))

end almost_complex_lattice_automorphic.weight_decomposition_proximity.valuation_filtration_and_conjugate_bounds
