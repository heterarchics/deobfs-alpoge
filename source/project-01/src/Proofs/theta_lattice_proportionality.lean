import Proofs.theta_abelian_heights
import Proofs.galois_descent_lattice
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.structure_sigma_decomposition_and_lattice
open Matrix Filter Topology
open group_action_lifting.T (theta_function_transformation_theta_function_analytic_lattice subfield_bounded_by_D_w)
variable {g : ℕ} {ι G : Type} [Fintype ι] [AddCommGroup G] {Λ : AddSubgroup (Fin g → ℂ)}

omit [Fintype ι] in
theorem ae_proportional (k : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {A B : (Fin g → ℂ) → ι → ℂ} (dA : Differentiable ℂ A) (d_a_param : Differentiable ℂ B) (n : ∀ z, B z ≠ 0)
    (t : ∀ z (m : ℕ), m ≠ 0 → m • z ∈ Λ → ∃ c : ℂ, A z = c • B z)
    (p : ∀ l ∈ Λ, ∀ z, ∃ χ χ' β : ℂ, ‖χ‖ = 1 ∧ ‖χ'‖ = 1 ∧ A (z + l) = (χ * β) • A z ∧ B (z + l) = (χ' * β) • B z) : ∃ c : ℂ, ∀ z, A z = c • B z := by
  obtain ⟨⟨C, c1, c2⟩, de⟩ := polynomial_data_structure.lattice_span k
  have a := differentiable_pi.1 dA
  have b := differentiable_pi.1 d_a_param
  have sigma_fst_is_nat_fn : ∀ i j z, A z i * B z j = A z j * B z i := fun i j => congrFun (Continuous.ext_on de ((a i).continuous.mul (b j).continuous)
    ((a j).continuous.mul (b i).continuous) fun z ⟨m, m0, h⟩ => by
      obtain ⟨c, e⟩ := t z m m0 h
      simp only [e, Pi.smul_apply, smul_eq_mul]
      ring)
  choose j hj using fun z => Function.ne_iff.1 (n z)
  obtain ⟨c, e⟩ : ∃ c : (Fin g → ℂ) → ℂ, ∀ z i, A z i = c z * B z i :=
    ⟨fun z => A z (j z) / B z (j z), fun z i => by rw [div_mul_eq_mul_div, eq_div_iff (hj z), sigma_fst_is_nat_fn]⟩
  have commutator_N_d : Differentiable ℂ c := fun z => (((a (j z)) z).mul (((b (j z)) z).inv (hj z))).congr_of_eventuallyEq
    (((b (j z)).continuous.continuousAt.eventually_ne (hj z)).mono fun y o => ((mul_inv_eq_iff_eq_mul₀ o).2 (e y _)).symm)
  have pc : ∀ l ∈ Λ, ∀ z, ‖c (z + l)‖ = ‖c z‖ := fun l m z => by
    obtain ⟨χ, χ', β, h1, h2, h3, h4⟩ := p l m z
    have h_beta_4 : β ≠ 0 := fun o => n (z + l) (by rw [h4, o, mul_zero, zero_smul])
    have h5 := e (z + l) (j z)
    rw [h3, h4, Pi.smul_apply, Pi.smul_apply, e z, smul_eq_mul, smul_eq_mul] at h5
    have reduction_coordinate_height_dichotomy : c (z + l) * χ' = c z * χ := mul_right_cancel₀ (mul_ne_zero h_beta_4 (hj z)) (by linear_combination -h5)
    simpa [h1, h2] using congrArg norm reduction_coordinate_height_dichotomy
  obtain ⟨K, hK⟩ := c1.exists_bound_of_continuousOn commutator_N_d.continuous.continuousOn
  have mollified_bound : Bornology.IsBounded (Set.range c) := isBounded_iff_forall_norm_le.2 ⟨K, by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, m, o⟩ := c2 z
    rw [← add_sub_cancel w z, pc _ o]
    exact hK w m⟩
  exact ⟨c 0, fun z => funext fun i => (e z i).trans (by rw [commutator_N_d.apply_eq_apply_of_bounded mollified_bound z 0]; rfl)⟩

theorem sigma_fst_is_type_fn {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι k) (y : ι → k) : M.map e *ᵥ (e ∘ y) = e ∘ (M *ᵥ y) :=
  funext fun i => (RingHom.map_mulVec e M y i).symm

omit [Fintype ι] in
theorem sum_is_type_fn {k : Type} [Field k] (e : k →+* ℂ) (c : k) (y : ι → k) : e ∘ (c • y) = e c • (e ∘ y) := funext fun i => map_mul e c (y i)

theorem half_rank (M : Matrix ι ι ℂ) {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => M *ᵥ f z :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable.comp h

theorem tensor_extraction {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι ℂ) {w : ℂ} (h : w ≠ 0) : ∃ (r : ℂ → k) (N : Matrix ι ι k), r w = 1 ∧
    ∀ (x y : ι → k) (c : ℂ), M *ᵥ (e ∘ x) = c • (e ∘ y) → N *ᵥ x = r c • y := by
  let _ := e.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one k h
  have q : ∀ (a : ℂ) (b : k), r (a * e b) = r a * b := fun a b => by
    rw [mul_comm, mul_comm (r a)]
    exact r.map_smul b a
  refine ⟨r, M.map r, hr, fun x y c o => funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, map_sum, Function.comp_apply, q, Pi.smul_apply, smul_eq_mul, map_apply] using congrArg r (congrFun o i)

variable {e : Q →+* ℂ} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → ι → ℂ} {x : G → ι → Q}

theorem chi_extended (b : Base Λ u) (fin_measurable : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) (J : Matrix ι ι Q)
    (aeval_ring_hom_transcendence_composite_result : ∀ a, sieve_parameter_conditions (x (-a)) (J *ᵥ x a)) (j_cusp_form_discriminant_decay : ∀ a, 2 • a = 0 → J *ᵥ x a = x a) :
    ∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (subfield_bounded_by_D_w H z l + subfield_bounded_by_D_w H l l / 2)) • ϑ z := by
  obtain ⟨c, h⟩ := ae_proportional b.lattice_span.2 (half_rank (J.map e) fin_measurable.diff) (B := fun z => ϑ (-z)) (fin_measurable.diff.comp differentiable_id.neg) (fun z => n _) (fun z m m0 o => by
    obtain ⟨a, p⟩ := b.tor z m m0 o
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v (-z) (-a) (neg_mem p)
    obtain ⟨matrix_divisibility_implies_subspace_preservation, -, phi_preserves_sum_condition⟩ := aeval_ring_hom_transcendence_composite_result a
    rw [phi_preserves_sum_condition, sum_is_type_fn, smul_smul] at e2
    have c0 : c2 * e matrix_divisibility_implies_subspace_preservation ≠ 0 := fun o => n (-z) (by rw [e2, o, zero_smul])
    exact ⟨c1 / (c2 * e matrix_divisibility_implies_subspace_preservation), by rw [e1, e2, mulVec_smul, sigma_fst_is_type_fn, smul_smul, div_mul_cancel₀ _ c0]⟩) fun l m z => by
      obtain ⟨χ, h1, h2⟩ := fin_measurable.affine_transform l m
      obtain ⟨χ', h3, h4⟩ := fin_measurable.affine_transform (-l) (neg_mem m)
      refine ⟨χ, χ', _, h1, h3, by rw [h2, mulVec_smul], ?_⟩
      rw [neg_add, h4]
      simp [subfield_bounded_by_D_w, mulVec_neg]
  have f : ∀ z, 2 • z ∈ Λ → ϑ z = c • ϑ (-z) := fun z o => by
    obtain ⟨a, p⟩ := b.tor z 2 two_ne_zero o
    obtain ⟨c1, e1⟩ := v z a p
    have q := sub_mem (nsmul_mem p 2) ((b.ker.1 _).2 o)
    rw [Prod.smul_mk, Prod.mk_sub_mk, sub_self, sub_zero] at q
    rw [← h, e1, mulVec_smul, sigma_fst_is_type_fn, j_cusp_form_discriminant_decay a (b.ker.2 _ q)]
  have c1 : (1 : ℂ) = c := smul_left_injective ℂ (n 0) (by simpa using f 0 (by simp))
  intro l m z
  obtain ⟨χ, -, h2⟩ := fin_measurable.affine_transform l m
  obtain ⟨w, rfl⟩ : ∃ w, l = w + w := ⟨(1 / 2 : ℂ) • l, by rw [← add_smul, add_halves, one_smul]⟩
  have h3 := h2 (-w)
  have h4 : subfield_bounded_by_D_w H (-w) (w + w) + subfield_bounded_by_D_w H (w + w) (w + w) / 2 = 0 := by
    simp only [subfield_bounded_by_D_w, mulVec_neg, mulVec_add, dotProduct_neg, dotProduct_add]
    ring
  rw [h4, mul_zero, Complex.exp_zero, mul_one, neg_add_cancel_left, f w (by rwa [two_nsmul])] at h3
  rw [h2, ← smul_left_injective ℂ (n _) h3, ← c1, one_mul]

theorem linear_map_preserves_reduction (b : Base Λ u) (fin_measurable : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) {B : (Fin g → ℂ) → ι → ℂ} {y : G → ι → Q}
    (d_a_param : Differentiable ℂ B) (n' : ∀ z, B z ≠ 0) (v' : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, B z = c • (e ∘ y a)) (M : Matrix ι ι ℂ) (h : ∀ z, B z = M *ᵥ ϑ z) :
    ∃ N : Matrix ι ι Q, ∀ a, sieve_parameter_conditions (y a) (N *ᵥ x a) := by
  have k : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ M *ᵥ (e ∘ x a) = κ • (e ∘ y a) := fun a => by
    obtain ⟨z, p⟩ := b.mvpoly_eq_sum_monomials_from_support a
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v' z a p
    have one_le_I1 : c1 ≠ 0 := fun o => n z (by rw [e1, o, zero_smul])
    have one_le_two_pow_nat : c2 ≠ 0 := fun o => n' z (by rw [e2, o, zero_smul])
    exact ⟨c1⁻¹ * c2, mul_ne_zero (inv_ne_zero one_le_I1) one_le_two_pow_nat, by rw [mul_smul, ← e2, h, e1, mulVec_smul, inv_smul_smul₀ one_le_I1]⟩
  choose κ kappa_witness hκ using k
  obtain ⟨r, N, r1, r2⟩ := tensor_extraction e M (kappa_witness 0)
  have q : ∀ z a, (z, a) ∈ u → N.map e *ᵥ ϑ z = (e (r (κ a)) / κ a) • B z := fun z a p => by
    obtain ⟨c1, e1⟩ := v z a p
    rw [h, e1, mulVec_smul, mulVec_smul, sigma_fst_is_type_fn, r2 _ _ _ (hκ a), sum_is_type_fn, hκ, smul_comm _ c1, smul_smul _ (κ a), div_mul_cancel₀ _ (kappa_witness a)]
  obtain ⟨c, hc⟩ := ae_proportional b.lattice_span.2 (half_rank (N.map e) fin_measurable.diff) d_a_param n' (fun z m m0 o => (b.tor z m m0 o).elim fun a p => ⟨_, q z a p⟩) fun l m z => by
    obtain ⟨χ, h1, h2⟩ := fin_measurable.affine_transform l m
    exact ⟨χ, χ, _, h1, h1, by rw [h2, mulVec_smul], by rw [h, h, h2, mulVec_smul]⟩
  have w : ∀ a, e (r (κ a)) / κ a = c := fun a => (b.mvpoly_eq_sum_monomials_from_support a).elim fun z p => smul_left_injective ℂ (n' z) ((q z a p).symm.trans (hc z))
  refine ⟨N, fun a => ?_⟩
  have o : r (κ a) ≠ 0 := fun o => by
    have := (w 0).trans (w a).symm
    rw [r1, o, map_one, map_zero, zero_div] at this
    exact one_div_ne_zero (kappa_witness 0) this
  exact ⟨(r (κ a))⁻¹, inv_ne_zero o, by rw [r2 _ _ _ (hκ a), inv_smul_smul₀ o]⟩

theorem main_result_6_2 {g' : ℕ} (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z y : Fin g → ℂ) : subfield_bounded_by_D_w (Nᴴ * H * N) z y = subfield_bounded_by_D_w H (N *ᵥ z) (N *ᵥ y) := by
  rw [subfield_bounded_by_D_w, subfield_bounded_by_D_w, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem triple_span_set {g' : ℕ} (N : Matrix (Fin g') (Fin g) ℂ) {f : (Fin g' → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => f (N *ᵥ z) :=
  h.comp (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

theorem equiv_centers {g' : ℕ} {Λ' : AddSubgroup (Fin g' → ℂ)} {u' : AddSubgroup ((Fin g' → ℂ) × G)} (b : Base Λ' u') {z : Fin g' → ℂ} {a a' : G} (p : (z, a) ∈ u')
    (q : (z, a') ∈ u') : a = a' :=
  sub_eq_zero.1 (b.ker.2 _ (by simpa using sub_mem p q))

theorem function_agrees_on_subgroup_implies_invariant_equal {h h' : G → ℝ} (Γ : AddSubgroup G) (o : ∀ a ∈ Γ, h a = h' a) : ∀ a ∈ Γ, quadratic_limit_function h a = quadratic_limit_function h' a := fun a m => by
  simp only [quadratic_limit_function, o _ (nsmul_mem m _)]

end theta_abelian_variety_heights.P.structure_sigma_decomposition_and_lattice
