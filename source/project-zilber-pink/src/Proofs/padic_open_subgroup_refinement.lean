import Proofs.adic_density_averaging

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : full_setup_structure p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ}
theorem open_subgroup_refinement_for_finite_set (T : S.hypotheses_structure_linearization_hypotheses ζ A) {N : Subgroup S.G} (n : N ∈ S.𝒪) (s : Finset S.Λ) : (∀ w ∈ s, w ∈ A) →
    ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ w ∈ s, S.symplectic_structure N' w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨N, n, le_rfl, nofun⟩
  | insert w s _ ih =>
    intro h
    obtain ⟨N₁, n₁, l, q⟩ := ih fun w u => h w (mem_insert_of_mem u)
    obtain ⟨N₂, n₂, q'⟩ := (T.submatrix_2.2 w (h w (mem_insert_self _ _))).2
    obtain ⟨N₃, n₃, l'⟩ := (T.top_divides_y0 N₁ n₁).2.2.1 N₂ n₂
    exact ⟨N₃, n₃, fun g u => l (l' u).1, forall_mem_insert _ _ _ |>.2 ⟨fun g u => q' g (l' u).2, fun w v g u => q w v g (l' u).1⟩⟩

theorem main_implies_secondary_implication : p_adic_convergence_implies_cohomological_decomposition := fun theta_log_map p _ S ζ A _ T N n => by
  classical
  have bounded_of_succ := den theta_log_map T.odd
  obtain ⟨m, a, b, α, h1, h2, -⟩ := T.bas N n
  obtain ⟨N₀, n₀, z⟩ := T.Z_F_family 2⁻¹ (by norm_num)
  obtain ⟨N₁, n₁, l₁⟩ := (T.top_divides_y0 N n).2.2.1 N₀ n₀
  have ha := fun i => h1 (a i) (.inr ⟨i, .inl rfl⟩)
  have hb := fun i => h1 (b i) (.inr ⟨i, .inr rfl⟩)
  obtain ⟨N', n', l, q⟩ := open_subgroup_refinement_for_finite_set T n₁ (univ.image a ∪ univ.image b) fun w u => by
    rcases mem_union.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := mem_image.1 u
    exacts [(ha i).1, (hb i).1]
  obtain ⟨_, t1, t2, sum_bounded_by_next_growth⟩ := averaging_operator_properties T n
  refine ⟨N', n', fun g u => (l₁ (l u)).1, fun γ u z0 x f => ?_⟩
  have integer_matrix_one : ‖S.z γ‖ < 1 := (z γ (l₁ (l u)).2).trans_lt (by norm_num)
  have semiconj_map : ∀ i, S.a γ (a i) = a i := fun i => q _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) γ u
  have countable_alg_closed : ∀ i, S.a γ (b i) = b i := fun i => q _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))) γ u
  have e : x = ∑ i, a i * transpose_2 N (b i * x) := by
    simp only [t1, mul_sum, map_mul, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, fun c : S.χ.ker ⧸ N.subgroupOf S.χ.ker => h2 _ c.out.2]
    have k : ∀ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, c.out.1 ∈ N ↔ ((1 : S.χ.ker) : _ ⧸ N.subgroupOf S.χ.ker) = c := fun c => by
      conv_rhs => rw [← c.out_eq', ← QuotientGroup.mk, QuotientGroup.eq, inv_one, one_mul]
      rfl
    simp only [k, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rw [quotient_representative_action_independent f]
    exact (a_le_t_minus_invR_times_J x).symm
  have f' := fun i => sum_bounded_by_next_growth _ (fixed_points_closed_under_mul (hb i).2.1 f)
  refine ⟨?_, fun h => ?_, fun h g v w => span_implies T bounded_of_succ integer_matrix_one z0 (.inl n) (l₁ (l u)).1 f h v w⟩
  · choose c y c1 c2 abs_le_one_cases main_result_step_three linear_bound_coefficient using fun i => scaled_cardinality T bounded_of_succ integer_matrix_one z0 (f' i).1
    have k : ∀ c : Fin m → S.Λ, (∀ i, ‖c i‖ ≤ p ^ 3 * ‖transpose_2 N (b i * x)‖) → ‖∑ i, a i * c i‖ ≤ p ^ 5 * ‖x‖ := fun c h =>
      finite_sum_in_subring (by positivity) fun i => (norm_mul_le _ _).trans ((mul_le_mul (ha i).2.2 ((h i).trans (mul_le_mul_of_nonneg_left
        ((t2 _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb i).2.2 (norm_nonneg _)))) (by positivity)))
        (norm_nonneg _) zeta_eval_pair.le).trans_eq (by ring))
    refine ⟨_, _, fun g v => (map_sum _ _ _).trans (sum_congr rfl fun i _ => fixed_points_closed_under_mul (ha i).2.1 (fun g v => c1 i g v.2) g v),
      (map_sum _ _ _).trans (sum_congr rfl fun i _ => by rw [map_mul, semiconj_map, c2]), e.trans ?_, k c main_result_step_three, k y linear_bound_coefficient⟩
    rw [map_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [abs_le_one_cases i, map_mul, semiconj_map]; ring
  · have g1 : S.symplectic_structure (N ⊓ S.χ.ker) (S.a γ x - x) := fun g v => by
      rw [map_sub, f g v, ← abs_bound, show g * γ = γ * (γ⁻¹ * g * γ) by group, abs_bound,
        f _ ⟨(T.top_divides_y0 N n).1.conj_mem' _ v.1 _, (MonoidHom.normal_ker _).conj_mem' _ v.2 _⟩]
    have k : ∀ i, S.a γ (transpose_2 N (b i * x)) - transpose_2 N (b i * x) = transpose_2 N (b i * (S.a γ x - x)) := fun i => by
      rw [(f' i).2 γ (l₁ (l u)).1, map_mul, countable_alg_closed, t1, t1, t1, ← sum_sub_distrib]
      simp only [mul_sub, map_sub]
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, semiconj_map, step_2a5_reduction T bounded_of_succ integer_matrix_one z0 (f' i).1 (by rw [k, (sum_bounded_by_next_growth _ (fixed_points_closed_under_mul (hb i).2.1 g1)).2 γ (l₁ (l u)).1, map_mul, countable_alg_closed, h])]

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.p_adic_density_averaging
