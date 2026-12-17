import Proofs.ad_map_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
open Matrix L
open frobenius_lift_framework (is_clearable_by_scaling map_int_to_rat)
open W (integrality_conditions_main irreducibility_and_nonzero)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M N : ℕ}
def compatible_subring_structure (D : data_bundle_almost_complex_lattice_automorphic) : Subgroup (∀ l : e7_structure, degree_bound_transfer D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : e7_structure, (a l)⁻¹ * shifted_finsupp_construction l q ∈ centralizer_submonoid D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, one_le_y_x, y2⟩ := q M m
    obtain ⟨N, n⟩ := exists_integral_bound y
    obtain ⟨x, x1, c0_prime_bound⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 one_le_y_x, fun l => ?_⟩
    convert mul_mem (y2 l) (conjugate_in_smaller_subgroup n.1 (Q_D_maps_to_G_over_Qp one_le_y_x l) ((membership_char_q_scaled n.1).2 n l) (c0_prime_bound l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, one_le_y_x, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := exists_integral_bound y
    obtain ⟨x, x1, c0_prime_bound⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert conjugate_in_smaller_subgroup n.1 (mul_mem (mem_implies_mem_G (y2 l)) (inv_mem (Q_D_maps_to_G_over_Qp one_le_y_x l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ mul_closed_in (mem_implies_valuation_one (y2 l))
      (inv_closed_in ((membership_char_q_scaled n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (c0_prime_bound l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem local_field_bound (surjectivity_onto_X : unipotent_surjection_statement) (l : ℕ) [Fact l.Prime] : unipotent_radical_subgroup D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := surjectivity_onto_X (D.n + 2)
  exact (h _ D.L _ (p_adic_val l) _ ⟨le_rfl, (inv_mul_cancel₀ ((p_adic_val l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (M_nonsingular D.mem)))).ge⟩).1
theorem valuation_le_comap_mulSingle (map_preserves_matrix : E.nilpotent_exp_approximation) (surjectivity_onto_X : unipotent_surjection_statement) (s : irreducibility_and_nonzero D) (l : e7_structure) : unipotent_radical_subgroup D.L ℚ_[l] ≤ (compatible_subring_structure D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, one_le_y_x, y2⟩ M m => ?_
  obtain ⟨p, two_pow_le_ack_three, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, e_base_sequence, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := sup_valuation_norm_pos (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := map_preserves_matrix D l (p * M') y (implies_E s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) one_le_y_x _ (div_pos o e_base_sequence)
  obtain ⟨q, q_bracket_bound, rfl⟩ := exists_g_eq_alpha p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, q_bracket_bound, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := lifting_condition_integrality_embedding_bounded.mul (v := p_adic_val l') (A := g⁻¹.1) (B := (shifted_finsupp_construction l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ a_le_t_minus_invR_times_J_with_Q i j :).le) e_base_sequence.le (div_pos o e_base_sequence).le
    rw [mul_div_cancel₀ _ e_base_sequence.ne', mul_sub, g.inv_mul] at t
    exact is_relation_secondary_result (norm_nonneg _) (bounded_by_G_intro _) (mul_mem (inv_mem (local_field_bound surjectivity_onto_X _ (Subgroup.subset_closure ⟨y, one_le_y_x, y2⟩))) (Q_D_maps_to_G_over_Qp q_bracket_bound _))
      (valuation_rank_monotone t (padic_norm_monotone_under_divisibility (dvd_mul_right _ _))) (valuation_solve_linear_system t o.le ((padic_norm_monotone_under_divisibility (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * shifted_finsupp_construction l' q).mul_inv identity_matrix_degree_zero)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact is_relation_secondary_result (norm_nonneg _) (bounded_by_G_intro _) (Q_D_maps_to_G_over_Qp q_bracket_bound _) (valuation_rank_monotone (coprime_norm_bound a3 c') ((padic_norm_monotone_under_divisibility (dvd_mul_left _ _)).trans (by simp [u])))
      (valuation_rank_monotone ((membership_char_q_scaled a2.1).2 a2 l').2 (by simp [u]))
theorem norm_bound_via_real_span (map_preserves_matrix : E.nilpotent_exp_approximation) (surjectivity_onto_X : unipotent_surjection_statement) : heat_kernel_expansion := fun D s T g M m a b => by
  refine (?_ : g ∈ compatible_subring_structure D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (valuation_le_comap_mulSingle map_preserves_matrix surjectivity_onto_X s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
