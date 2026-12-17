import Proofs.theta_abelian_heights
import Proofs.integral_closure_analytic
import Proofs.galois_descent_lattice
import Proofs.automorphic_form_data
set_option autoImplicit false

namespace theta_abelian_variety_heights.P
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K
theorem sum_of_well_defined_families (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ql : theta_abelian_variety_heights.frobenius_degree_bound) (cmp : theta_abelian_variety_heights.bounded_height_difference) (height_bounded_symmetric_assembly : theta_abelian_variety_heights.height_bounded_symmetric) : theta_abelian_variety_heights.height_subadditivity_theta_abelian_variety_heights := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := height_bounded_symmetric_assembly g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := height_bounded_symmetric_assembly g G e Λ u B I H y s
  obtain ⟨s1_witness, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨h_s2_exists, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (automorphic_form_data_2.sym (automorphic_form_data_2.monomial_power_basis H₁) t₁.diff n₁ t₁.affine_transform v₁).product_powers j
  have f₂ := automorphic_form_data_2.sym (automorphic_form_data_2.monomial_power_basis H₂) t₂.diff n₂ t₂.affine_transform v₂
  have α := f₁.to_function f₂
  have β := (automorphic_form_data_2.sym (automorphic_form_data_2.monomial_power_basis H) t.diff n t.affine_transform v).product_powers k
  rw [automorphic_form_data_2.linear_map_preserves_reduction h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.proj_comp_distrib
  obtain ⟨⟨C, cp, hC⟩, -⟩ := polynomial_data_structure.lattice_span B.lattice_span.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.injective_linear_preserves_rank z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.affine_transform _ h.2 w
      have p' := β.affine_transform _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * quadratic_limit_function (ht ∘ y₁) a ≤ k * quadratic_limit_function (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.mvpoly_eq_sum_monomials_from_support a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (to_function (product_powers j (to_function (y₁ a) (y₁ (-a)))) (to_function (y₂ a) (y₂ (-a)))) - ht (product_powers k (to_function (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (product_powers j (to_function (y₁ a) (y₁ (-a)))) (to_function (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (f₂.ne z) r),
      (hk _ I (to_function (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (to_function (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (n₁ z) r) ((v₁ _ _ m').elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (n z) r) ((v _ _ m').elim fun _ r => automorphic_form_data_2.scalar_factor_nonzero (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (to_function (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine automorphic_form_data_2.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end theta_abelian_variety_heights.P
