import Proofs.ad_map_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
open Matrix L
open frobenius_lift_framework (is_clearable_by_scaling map_int_to_rat)
open W (integrality_conditions_main irreducibility_and_nonzero)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M N : ℕ}
section
variable {δ w : algebraic_group_decomposition D.n} (g : local_data_structure_weight_decomposition_proximity D M δ w) {q q' : algebraic_group_decomposition D.n}
theorem bound_le_K_prime (l : e7_structure) : centralizer_submonoid D M l ≤ g.K' l := by rw [centralizer_submonoid, normalized_eval_congruence g.pos.2.1]; exact (g.lo l).tag_of.2.2.1
theorem norm_relation_at_place (l : e7_structure) : shift_le_out (p_adic_val l) ‖(M : ℚ_[l])‖⁻¹ (g.t l) := by rw [normalized_eval_congruence g.pos.2.1, inv_inv]; exact (g.lo l).tag_of.2.2.2.2
theorem membership_characterization_padic_centralizer_bound : q ∈ g.Γ.map parameterized_level_map ↔ q ∈ Q D ∧ ∀ l : e7_structure, shifted_finsupp_construction l q ∈ g.K' l := by
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨((mem_set_iff_norm_and_coprime three_pos dvd_rfl).1 ⟨γ, h.1, rfl⟩).1, Subgroup.mem_iInf.1 h.2⟩
  · obtain ⟨γ, h, rfl⟩ := (mem_set_iff_norm_and_coprime three_pos dvd_rfl).2 ⟨a, fun l => (g.lo l).tag_of.1 (b l)⟩
    exact ⟨γ, ⟨h, Subgroup.mem_iInf.2 b⟩, rfl⟩
theorem compatible_structure_canonical_family : lie_adjugation_intertwining.filtration_pair D g.Γ M := ⟨g.pos.2.1, g.pos.2.2.1, fun γ h => by
  obtain ⟨a, b⟩ := (mem_set_iff_norm_and_coprime g.pos.2.1 g.pos.2.2.1).1 ⟨γ, h, rfl⟩
  exact ⟨Subgroup.closure_mono (fun _ h => by exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 g.pos.2.2.1).trans (h.2 i j)⟩) h,
    Subgroup.mem_iInf.2 fun l => bound_le_K_prime g l (b l)⟩, inf_le_left⟩
theorem q_in_set_implies_bound (h : q ∈ g.pure_shimura_bounds_composite_structure) : is_clearable_by_scaling M q.1 := (membership_char_q_scaled g.pos.2.1).1 fun l => by
  obtain ⟨k, a, b⟩ := h.2 l
  simpa [mul_assoc] using mul_closed_in (mul_closed_in (mem_implies_valuation_one ((g.lo l).tag_of.2.1 a)) (norm_relation_at_place g l) one_pos.le (by positivity)) (mem_implies_valuation_one ((g.lo l).tag_of.1 b))
    (by positivity) one_pos.le
end
def zmod_char_group_homomorphism (M N : ℕ) (q : algebraic_group_decomposition D.n) : sq_matrix D.n (ZMod N) := fun i j => ((M * q.1 i j : ℚ).num : ZMod N)
theorem ratio_in_group_mod_N {q q' : algebraic_group_decomposition D.n} (a : q ∈ Q D) (a' : q' ∈ Q D) (b : is_clearable_by_scaling M q.1) (b' : is_clearable_by_scaling M q'.1) {N' : ℕ} (d : N * M ^ 2 ∣ N')
    (e : zmod_char_group_homomorphism M N' q' = zmod_char_group_homomorphism M N' q) (l : e7_structure) : shifted_finsupp_construction l (q'⁻¹ * q) ∈ centralizer_submonoid D N l := by
  have t : ∀ {q q' : algebraic_group_decomposition D.n}, is_clearable_by_scaling M q.1 → is_clearable_by_scaling M q'.1 → zmod_char_group_homomorphism M N' q' = zmod_char_group_homomorphism M N' q →
      lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖(N : ℚ_[l])‖ ((shifted_finsupp_construction l (q'⁻¹ * q)).1 - 1) := fun {q q'} b b' e => by
    have o := sup_valuation_norm_pos (p := l) b.1
    have := ((membership_char_q_scaled b.1).2 b' l).2.mul (s := ‖(N : ℚ_[l])‖ * ‖(M : ℚ_[l])‖) (B := (shifted_finsupp_construction l q).1 - (shifted_finsupp_construction l q').1) (fun i j => ?_)
      (by positivity) (by positivity)
    · rw [mul_sub, Units.inv_mul] at this
      rw [map_mul, map_inv]
      exact valuation_rank_monotone this (le_of_eq (by field_simp))
    obtain ⟨-, -, A, -, p, -⟩ := b
    obtain ⟨-, -, A', -, p', -⟩ := b'
    replace p : (A i j : ℚ) = M * q.1 i j := congrFun₂ p i j
    replace p' : (A' i j : ℚ) = M * q'.1 i j := congrFun₂ p' i j
    have e := congrFun₂ e i j
    rw [zmod_char_group_homomorphism, zmod_char_group_homomorphism, ← p, ← p', Rat.num_intCast, Rat.num_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c, e⟩ := (Int.natCast_dvd_natCast.2 d).trans e
    have : (M : ℚ_[l]) * ((q.1 i j : ℚ_[l]) - q'.1 i j) = M * (N * M * c) := by
      have : (M : ℚ) * (q.1 i j - q'.1 i j) = M * (N * M * c) := by rw [mul_sub, ← p, ← p', ← Int.cast_sub, e]; push_cast; ring
      exact_mod_cast this
    change ‖(q.1 i j : ℚ_[l]) - q'.1 i j‖ ≤ _
    rw [mul_left_cancel₀ (norm_pos_iff.1 o) this, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  refine is_relation_secondary_result (norm_nonneg _) (bounded_by_G_intro _) (Q_D_maps_to_G_over_Qp (mul_mem (inv_mem a') a) l) (t b b' e) ?_
  rw [← map_inv, _root_.mul_inv_rev, inv_inv]
  exact valuation_bound_implies_mem (t b' b e.symm) (bounded_by_G_intro _)
theorem card_zmod_matrix_space [NeZero N] : Fintype.card (sq_matrix D.n (ZMod N)) = N ^ D.n ^ 2 :=
  (Fintype.card_congr of.symm).trans (by simp [← pow_mul, sq])
theorem finite_transversal {α β : Type} [Fintype β] (S : Set α) (f : α → β) : ∃ R : Finset α, ↑R ⊆ S ∧ R.card ≤ Fintype.card β ∧
    ∀ a ∈ S, ∃ b ∈ R, f b = f a := by
  classical
  obtain ⟨R, a, b, c⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) S (f '' S).toFinset (by simp [Set.SurjOn])
  exact ⟨R, a, Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) b, fun x m =>
    Finset.mem_image.1 (c ▸ Set.mem_toFinset.2 ⟨x, m, rfl⟩)⟩
theorem eq_on_X_from_aeq (norm_bound_via_real_span : heat_kernel_expansion) : main_covering_bound_weight_decomposition_proximity := fun D M δ w g => by
  classical
  have m := g.pos.2.1
  have : NeZero (M ^ 3) := ⟨by positivity⟩
  have ce : ∀ q ∈ g.pure_shimura_bounds_composite_structure, ∀ q' ∈ g.pure_shimura_bounds_composite_structure, zmod_char_group_homomorphism M (M ^ 3) q' = zmod_char_group_homomorphism M (M ^ 3) q → ∀ l : e7_structure, shifted_finsupp_construction l (q'⁻¹ * q) ∈ g.K' l := fun q a q' a' e l =>
    bound_le_K_prime g l (ratio_in_group_mod_N a.1 a'.1 (q_in_set_implies_bound g a) (q_in_set_implies_bound g a') (dvd_of_eq (by ring)) e l)
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := finite_transversal g.pure_shimura_bounds_composite_structure (zmod_char_group_homomorphism M (M ^ 3))
  obtain ⟨q₀, integer_matrix_one, total_scale⟩ := g.q0
  choose 𝒮 s1 s2 using fun l => (g.lo l).sp
  have ex : ∀ k : ∀ l : g.T, 𝒮 l, ∃ q ∈ g.pure_shimura_bounds_composite_structure, ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * shifted_finsupp_construction l.1 q ∈ g.K' l := fun k => by
    choose u u1 double_submodule_via_product using fun l : g.T => (s2 l _ (k l).2).2.1
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := norm_bound_via_real_span D g.pos.1 g.T (fun l => if h : l ∈ g.T then (u ⟨l, h⟩)⁻¹ else 1) (M * M ^ 2) (by positivity)
      (fun l h => by rw [dite_eq_left h]; exact inv_mem (u1 ⟨l, h⟩)) fun l h => dite_eq_right h
    have t := fun l => mul_mem (bound_le_K_prime g l (conjugate_in_smaller_subgroup m (g.lo l).tag_of.2.2.2.1 (norm_relation_at_place g l) (pm_identity l))) (total_scale l)
    have t' : ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * shifted_finsupp_construction l.1 (q * q₀) ∈ g.K' l := fun l => by
      convert mul_mem (inv_mem (double_submodule_via_product l)) (t l) using 1
      rw [dite_eq_left l.2, map_mul]; group
    refine ⟨_, ⟨mul_mem q_bracket_bound integer_matrix_one, fun l => ?_⟩, t'⟩
    by_cases h : l ∈ g.T
    · exact ⟨_, (s2 l _ (k ⟨l, h⟩).2).1, t' ⟨l, h⟩⟩
    · refine ⟨1, one_mem _, ?_⟩
      convert t l using 1
      rw [dite_eq_right h, map_mul]; group
  choose f f1 f2 using ex
  have sp : ∀ k k', (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧ (shifted_finsupp_construction l (f k'))⁻¹ * d * shifted_finsupp_construction l (f k) ∈ base_case_prop D.L l) → k = k' :=
    fun k k' h => funext fun l => Subtype.ext <| by
      obtain ⟨d, a, b, c⟩ := h l l.2
      refine (s2 l _ (k l).2).2.2 _ (k' l).2 d a b ?_
      convert mul_mem (mul_mem ((g.lo l).tag_of.1 (f2 k' l)) c) (inv_mem ((g.lo l).tag_of.1 (f2 k l))) using 1
      group
  have nat_log_eval : Function.Injective (zmod_char_group_homomorphism M (M ^ 3) ∘ f) := fun k k' e => sp k k' fun l _ => ⟨1, one_mem _, one_mul _, by
    rw [mul_one, ← map_inv, ← map_mul]; exact (g.lo l).tag_of.1 (ce _ (f1 k) _ (f1 k') e.symm l)⟩
  have block_extract_lower_right : ↑(Finset.univ.image f) ⊆ g.pure_shimura_bounds_composite_structure := fun q a => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 a; exact f1 k
  refine ⟨compatible_structure_canonical_family g, fun _ => q_in_set_implies_bound g, R ∪ Finset.univ.image f, _, Finset.subset_union_right, ?_, ?_, fun q a => ?_, ⟨block_extract_lower_right, ?_⟩, ?_⟩
  · rw [Finset.coe_union]; exact Set.union_subset r1 block_extract_lower_right
  · rw [two_mul, pow_mul, ← card_zmod_matrix_space]
    exact (Finset.card_union_le _ _).trans (add_le_add r2 (Finset.card_image_le.trans (Fintype.card_le_of_injective _ nat_log_eval)))
  · obtain ⟨q', b, e⟩ := minimum_exponential_sum_implies_zero_derivative q a
    exact ⟨q', Finset.mem_union_left _ b, (membership_characterization_padic_centralizer_bound g).2 ⟨mul_mem (inv_mem (r1 b).1) a.1, ce q a q' (r1 b) e⟩⟩
  · simp only [Finset.forall_mem_image]
    exact fun k _ k' _ h => congrArg f (sp k k' h)
  · rw [Finset.card_image_of_injective _ nat_log_eval.of_comp, Finset.card_univ, Fintype.card_pi, ← g.T.prod_coe_sort]
    exact Finset.prod_congr rfl fun l _ => (Fintype.card_coe _).trans (s1 l)
end almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
