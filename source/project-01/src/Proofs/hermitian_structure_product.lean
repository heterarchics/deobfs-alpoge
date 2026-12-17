import Proofs.theta_abelian_heights
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace theta_abelian_variety_heights.P.hermitian_structure_product_properties
open group_action_lifting.T Matrix

section
variable {ι κ μ : Type}

theorem tensor_product_nonzero_hermitian_structure_product_properties {x : ι → ℂ} {y : κ → ℂ} (σ : μ ≃ ι × κ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun k => x (σ k).1 * y (σ k).2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h
  have h1 := congrFun h (σ.symm (i, j))
  simp only [Equiv.apply_symm_apply] at h1
  exact mul_ne_zero hi hj h1

theorem proportional_factorization {x x' : ι → ℂ} {y y' : κ → ℂ} {c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ i j, x i * y j = c * (x' i * y' j)) : (∃ a : ℂ, x = a • x') ∧ ∃ b : ℂ, y = b • y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨c * y' j / y j, funext fun i' => ?_⟩, c * x' i / x i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination h i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination h i j'

variable [Fintype ι] [Fintype κ] [Fintype μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : E → ι → ℂ} {Y : E → κ → ℂ}

theorem differentiable_product_reindex (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ fun w k => X w (σ k).1 * Y w (σ k).2 :=
  differentiable_pi.2 fun k => (differentiable_pi.1 hX (σ k).1).mul (differentiable_pi.1 hY (σ k).2)

theorem fderiv_product_proportional (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) {z t : E} {c : ℂ} (hx : X z ≠ 0)
    (hy : Y z ≠ 0) (h : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t = c • fun k => X z (σ k).1 * Y z (σ k).2) :
    (∃ a : ℂ, fderiv ℂ X z t = a • X z) ∧ ∃ b : ℂ, fderiv ℂ Y z t = b • Y z := by
  have F_a_relation : ∀ k, X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 =
      c * (X z (σ k).1 * Y z (σ k).2) := by
    intro k
    have a1 := hasFDerivAt_pi'.1 (hX z).hasFDerivAt (σ k).1
    have a2 := hasFDerivAt_pi'.1 (hY z).hasFDerivAt (σ k).2
    have a3 := hasFDerivAt_pi'.1 (differentiable_product_reindex σ hX hY z).hasFDerivAt k
    have iterated_double_bound_ackermann_five : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t k =
        X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 :=
      DFunLike.congr_fun (a3.unique (a1.mul a2)) t
    rw [← iterated_double_bound_ackermann_five, h]
    rfl
  have key : ∀ i j, X z i * fderiv ℂ Y z t j + Y z j * fderiv ℂ X z t i = c * (X z i * Y z j) := fun i j => by
    have := F_a_relation (σ.symm (i, j))
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨(c * Y z j - fderiv ℂ Y z t j) / Y z j, funext fun i' => ?_⟩,
    (c * X z i - fderiv ℂ X z t i) / X z i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination key i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination key i j'
end

variable {g g' m : ℕ} {I I' : Type} [Fintype I] [Fintype I']

theorem quadratic_form_congruence (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z l : Fin g → ℂ) :
    subfield_bounded_by_D_w (Nᴴ * H * N) z l = subfield_bounded_by_D_w H (N *ᵥ z) (N *ᵥ l) := by
  unfold subfield_bounded_by_D_w
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem bilinear_c_function_identities (H H' : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : subfield_bounded_by_D_w (H + H') z l = subfield_bounded_by_D_w H z l + subfield_bounded_by_D_w H' z l := by
  unfold subfield_bounded_by_D_w
  rw [add_mulVec, dotProduct_add]

theorem hermitian_congruence_preserves_structure {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {H : Matrix (Fin g') (Fin g') ℂ}
    {ϑ : (Fin g' → ℂ) → I → ℂ} (t : theta_function_transformation_theta_function_analytic_lattice Λ' H ϑ) (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') :
    theta_function_transformation_theta_function_analytic_lattice Λ (Nᴴ * H * N) fun z => ϑ (N *ᵥ z) := by
  refine ⟨isHermitian_conjTranspose_mul_mul N t.star_self_adjoint_expression,
    t.diff.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)).differentiable, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.affine_transform _ (hN l hl)
  refine ⟨χ, h1, fun z => ?_⟩
  rw [quadratic_form_congruence, quadratic_form_congruence, mulVec_add]
  exact h2 _

theorem hermitian_structure_additive {Λ : AddSubgroup (Fin g → ℂ)} {H H' : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}
    {threshold_val : (Fin g → ℂ) → I' → ℂ} (t : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (t' : theta_function_transformation_theta_function_analytic_lattice Λ H' threshold_val) :
    theta_function_transformation_theta_function_analytic_lattice Λ (H + H') fun z (p : I × I') => ϑ z p.1 * threshold_val z p.2 := by
  refine ⟨t.star_self_adjoint_expression.add t'.star_self_adjoint_expression, differentiable_product_reindex (Equiv.refl _) t.diff t'.diff, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.affine_transform l hl
  obtain ⟨χ', h_coeff_eq_13, h2'⟩ := t'.affine_transform l hl
  refine ⟨χ * χ', by rw [norm_mul, h1, h_coeff_eq_13, one_mul], fun z => funext fun p => ?_⟩
  have e : (Real.pi : ℂ) * (subfield_bounded_by_D_w (H + H') z l + subfield_bounded_by_D_w (H + H') l l / 2) =
      Real.pi * (subfield_bounded_by_D_w H z l + subfield_bounded_by_D_w H l l / 2) + Real.pi * (subfield_bounded_by_D_w H' z l + subfield_bounded_by_D_w H' l l / 2) := by
    rw [bilinear_c_function_identities, bilinear_c_function_identities]
    ring
  rw [e, Complex.exp_add, h2, h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {e : Q →+* ℂ}

theorem hermitian_pair_additive {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H H' : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} {y' : G → I' → Q} (s : graded_system e Λ u H y) (s' : graded_system e Λ u H' y') :
    graded_system e Λ u (H + H') fun a => to_function (y a) (y' a) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  obtain ⟨threshold_val, t', n', v'⟩ := s'.ex
  refine ⟨_, hermitian_structure_additive t t', fun z => tensor_product_nonzero_hermitian_structure_product_properties (Equiv.refl _) (n z) (n' z), fun z a h => ?_⟩
  obtain ⟨c, hc⟩ := v z a h
  obtain ⟨c', hc'⟩ := v' z a h
  refine ⟨c * c', funext fun p => ?_⟩
  rw [hc, hc']
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, to_function, map_mul]
  ring

theorem hermitian_structure_map {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g') (Fin g') ℂ} {y : G' → I → Q} (s : graded_system e Λ' u' H y)
    (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (f : G → G')
    (hf : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') : graded_system e Λ u (Nᴴ * H * N) (y ∘ f) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  exact ⟨_, hermitian_congruence_preserves_structure t N hN, fun z => n _, fun z a h => v _ _ (hf z a h)⟩

theorem hermitian_structure_trivial (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) :
    graded_system e Λ u 0 fun (_ : G) (_ : Unit) => (1 : Q) := by
  refine ⟨fun _ _ => 1, ⟨isHermitian_zero, differentiable_const _, fun l _ => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z h => one_ne_zero (congrFun h ()), fun z a _ => ⟨1, funext fun _ => by simp⟩⟩
  simp [subfield_bounded_by_D_w]

theorem hermitian_structure_nonvanishing {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} (B : Base Λ u) (s : graded_system e Λ u H y) (a : G) : y a ≠ 0 := by
  obtain ⟨ϑ, -, n, v⟩ := s.ex
  obtain ⟨z, hz⟩ := B.mvpoly_eq_sum_monomials_from_support a
  obtain ⟨c, hc⟩ := v z a hz
  intro h
  refine n z (funext fun i => ?_)
  rw [hc, h]
  simp

theorem hom {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') (N : Matrix (Fin g') (Fin g) ℂ)
    (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (h : ∀ z a, (z, a) ∈ u → ∃ a', (N *ᵥ z, a') ∈ u') :
    ∃ f : G →+ G', ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := by
  choose ζ hζ using B.mvpoly_eq_sum_monomials_from_support
  choose f hf using fun a => h _ a (hζ a)
  have key : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := fun z a m => by
    have m1 := sub_mem m (hζ a)
    rw [Prod.mk_sub_mk, sub_self] at m1
    have rho_inv_mul_eq_one := add_mem ((B'.ker.1 _).2 (hN _ ((B.ker.1 _).1 m1))) (hf a)
    rwa [Prod.mk_add_mk, zero_add, mulVec_sub, sub_add_cancel] at rho_inv_mul_eq_one
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, key⟩
  have m := sub_mem (key _ _ (add_mem (hζ a) (hζ b))) (add_mem (hf a) (hf b))
  have m' : (N *ᵥ (ζ a + ζ b) - (N *ᵥ ζ a + N *ᵥ ζ b), f (a + b) - (f a + f b)) ∈ u' := m
  rw [mulVec_add, sub_self] at m'
  exact sub_eq_zero.1 (B'.ker.2 _ m')

theorem finset_inr_embedding (hk : tensor_extension_with_matrix_compatibility) (height_bounded_symmetric_assembly : height_bounded_symmetric) (sum_of_well_defined_families : height_subadditivity_theta_abelian_variety_heights) {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) {H H' : Matrix (Fin g) (Fin g) ℂ} {y : G → I → Q} {y' : G → I' → Q} (s : graded_system e Λ u H y)
    (s' : graded_system e Λ u H' y') : (H = H' → quadratic_limit_function (ht ∘ y) = quadratic_limit_function (ht ∘ y')) ∧
      ∀ a, quadratic_limit_function (ht ∘ fun a => to_function (y a) (y' a)) a = quadratic_limit_function (ht ∘ y) a + quadratic_limit_function (ht ∘ y') a := by
  refine ⟨fun h => funext fun a => le_antisymm ?_ ?_, fun a => ?_⟩
  · simpa using sum_of_well_defined_families g G e Λ u B I Unit I' H 0 H' y _ y' 1 1 s (hermitian_structure_trivial Λ u) s' (by rw [add_zero, h]) a
  · simpa using sum_of_well_defined_families g G e Λ u B I' Unit I H' 0 H y' _ y 1 1 s' (hermitian_structure_trivial Λ u) s (by rw [add_zero, h]) a
  · have t := ((height_bounded_symmetric_assembly g G e Λ u B I H y s).1.1 a).add ((height_bounded_symmetric_assembly g G e Λ u B I' H' y' s').1.1 a)
    refine Filter.Tendsto.limUnder_eq (t.congr fun n => ?_)
    have k := (hk I I' (y (n • a)) (y' (n • a))).2.2.2.1 (hermitian_structure_nonvanishing B s _) (hermitian_structure_nonvanishing B s' _)
    simp only [Function.comp_apply]
    rw [k, add_div]

theorem span_membership_via_generators (L : (Fin g → ℂ) →L[ℂ] (Fin m → ℂ)) {S : Set (Fin g → ℂ)} {T : Set (Fin m → ℂ)}
    (hS : Submodule.span ℝ S = ⊤) (h : ∀ x ∈ S, L x ∈ T) (z : Fin g → ℂ) : L z ∈ Submodule.span ℝ T := by
  have k : Submodule.span ℝ S ≤ (Submodule.span ℝ T).comap (L.toLinearMap.restrictScalars ℝ) :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (h x hx)
  rw [hS] at k
  exact k Submodule.mem_top

theorem split (g g' : ℕ) : ∃ Φ : (Fin (g + g') → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ),
    ∀ z z', Φ (Fin.append z z') = (z, z') := by
  let L : (Fin (g + g') → ℂ) →ₗ[ℂ] (Fin g → ℂ) × (Fin g' → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Fin.castAdd g')).prod (LinearMap.funLeft ℂ ℂ (Fin.natAdd g))
  have e : ∀ z z', L (Fin.append z z') = (z, z') := fun z z' =>
    Prod.ext (funext fun i => Fin.append_left z z' i) (funext fun i => Fin.append_right z z' i)
  refine ⟨(LinearEquiv.ofBijective L ⟨fun w w' h => funext fun i => ?_, fun p => ⟨_, e p.1 p.2⟩⟩).toContinuousLinearEquiv, e⟩
  exact Fin.addCases (fun i => congrFun (congrArg Prod.fst h) i) (fun i => congrFun (congrArg Prod.snd h) i) i

variable (Φ : (Fin m → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ))

def probability_x (Λ : AddSubgroup (Fin g → ℂ)) (Λ' : AddSubgroup (Fin g' → ℂ)) : AddSubgroup (Fin m → ℂ) :=
  (Λ.prod Λ').comap (Φ : (Fin m → ℂ) →+ (Fin g → ℂ) × (Fin g' → ℂ))

theorem mem_adjoin_iff_coeff_in_O {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {w : Fin m → ℂ} :
    w ∈ probability_x Φ Λ Λ' ↔ (Φ w).1 ∈ Λ ∧ (Φ w).2 ∈ Λ' := Iff.rfl

theorem prod_preserves_property {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} (h : lattice_relation_data Λ) (h' : lattice_relation_data Λ') :
    lattice_relation_data (probability_x Φ Λ Λ') := by
  haveI := h.1
  haveI := h'.1
  refine ⟨DiscreteTopology.of_continuous_injective (β := Λ × Λ')
    (f := fun w : probability_x Φ Λ Λ' => (⟨(Φ w).1, w.2.1⟩, ⟨(Φ w).2, w.2.2⟩)) ?_ fun w w' e => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · have c : Continuous fun w : probability_x Φ Λ Λ' => Φ w := Φ.continuous.comp continuous_subtype_val
    exact (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)
  · exact Subtype.ext (Φ.injective (Prod.ext (congrArg (fun p : Λ × Λ' => p.1.1) e) (congrArg (fun p : Λ × Λ' => p.2.1) e)))
  · have e : w = Φ.symm ((Φ w).1, 0) + Φ.symm (0, (Φ w).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, Φ.symm_apply_apply]
    rw [e]
    refine add_mem (span_membership_via_generators (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ _)) h.2 (fun x hx => ?_) (Φ w).1)
      (span_membership_via_generators (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ _ _)) h'.2 (fun x hx => ?_) (Φ w).2)
    · refine (mem_adjoin_iff_coeff_in_O Φ (w := Φ.symm (x, 0))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨hx, zero_mem _⟩
    · refine (mem_adjoin_iff_coeff_in_O Φ (w := Φ.symm (0, x))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨zero_mem _, hx⟩

theorem product_of_bilinear_sections {μ : Type} [Fintype μ] (σ : μ ≃ I × I') {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {X : (Fin g → ℂ) → I → ℂ} {Y : (Fin g' → ℂ) → I' → ℂ} (h : T_analytic_structure (RingHom.id ℂ) Λ X) (h' : T_analytic_structure (RingHom.id ℂ) Λ' Y) :
    T_analytic_structure (RingHom.id ℂ) (probability_x Φ Λ Λ') fun w k => X (Φ w).1 (σ k).1 * Y (Φ w).2 (σ k).2 := by
  let p1 : (Fin m → ℂ) →L[ℂ] (Fin g → ℂ) := (ContinuousLinearMap.fst ℂ _ _).comp Φ.toContinuousLinearMap
  let p2 : (Fin m → ℂ) →L[ℂ] (Fin g' → ℂ) := (ContinuousLinearMap.snd ℂ _ _).comp Φ.toContinuousLinearMap
  have d1 : ∀ z, HasFDerivAt (fun w => X (Φ w).1) ((fderiv ℂ X (Φ z).1).comp p1) z := fun z =>
    HasFDerivAt.comp (f := p1) z (h.diff (p1 z)).hasFDerivAt p1.hasFDerivAt
  have d2 : ∀ z, HasFDerivAt (fun w => Y (Φ w).2) ((fderiv ℂ Y (Φ z).2).comp p2) z := fun z =>
    HasFDerivAt.comp (f := p2) z (h'.diff (p2 z)).hasFDerivAt p2.hasFDerivAt
  have D1 : Differentiable ℂ fun w => X (Φ w).1 := fun z => (d1 z).differentiableAt
  have D2 : Differentiable ℂ fun w => Y (Φ w).2 := fun z => (d2 z).differentiableAt
  refine ⟨differentiable_product_reindex σ D1 D2, fun z => tensor_product_nonzero_hermitian_structure_product_properties σ (h.ne _) (h'.ne _), fun z w => ?_, fun z t c k => ?_, ?_,
    fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [mem_adjoin_iff_coeff_in_O, map_sub, Prod.fst_sub, Prod.snd_sub, ← h.inj, ← h'.inj]
    constructor
    · rintro ⟨c, hc⟩
      refine proportional_factorization (c := c) (h.ne _) (h'.ne _) fun i j => ?_
      have := congrFun hc (σ.symm (i, j))
      simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      refine ⟨a * b, funext fun k => ?_⟩
      rw [ha, hb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := fderiv_product_proportional σ D1 D2 (h.ne _) (h'.ne _) k
    rw [(d1 z).fderiv] at ha
    rw [(d2 z).fderiv] at hb
    refine Φ.injective ?_
    rw [map_zero]
    exact Prod.ext (h.injective_linear_preserves_rank _ (Φ t).1 a ha) (h'.injective_linear_preserves_rank _ (Φ t).2 b hb)
  · obtain ⟨C, hC, hc⟩ := h.compact_set_of_matrices
    obtain ⟨C', hC', hc'⟩ := h'.compact_set_of_matrices
    refine ⟨Φ.symm '' (C ×ˢ C'), (hC.prod hC').image Φ.symm.continuous, fun z => ?_⟩
    obtain ⟨w, m1, l1⟩ := hc (Φ z).1
    obtain ⟨w', rho_inv_mul_eq_one, sum_type_cardinality_bound⟩ := hc' (Φ z).2
    refine ⟨_, ⟨(w, w'), ⟨m1, rho_inv_mul_eq_one⟩, rfl⟩, ?_⟩
    rw [mem_adjoin_iff_coeff_in_O, map_sub, Φ.apply_symm_apply]
    exact ⟨l1, sum_type_cardinality_bound⟩

def symmetric_poly_homogeneous (u : AddSubgroup ((Fin g → ℂ) × G)) (u' : AddSubgroup ((Fin g' → ℂ) × G')) : AddSubgroup ((Fin m → ℂ) × (G × G')) where
  carrier := {p | ((Φ p.1).1, p.2.1) ∈ u ∧ ((Φ p.1).2, p.2.2) ∈ u'}
  add_mem' := fun {p q} hp hq => by
    have e : Φ (p + q).1 = Φ p.1 + Φ q.1 := map_add Φ p.1 q.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := by
    have e : Φ (0 : (Fin m → ℂ) × (G × G')).1 = 0 := map_zero Φ
    rw [Set.mem_setOf_eq, e]
    exact ⟨zero_mem u, zero_mem u'⟩
  neg_mem' := fun {p} hp => by
    have e : Φ (-p).1 = -Φ p.1 := map_neg Φ p.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨neg_mem hp.1, neg_mem hp.2⟩

theorem mem_prod_base_add_subgroup {u : AddSubgroup ((Fin g → ℂ) × G)} {u' : AddSubgroup ((Fin g' → ℂ) × G')} {w : Fin m → ℂ} {a : G × G'} :
    (w, a) ∈ symmetric_poly_homogeneous Φ u u' ↔ ((Φ w).1, a.1) ∈ u ∧ ((Φ w).2, a.2) ∈ u' := Iff.rfl

theorem prod_is_base {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') : Base (probability_x Φ Λ Λ') (symmetric_poly_homogeneous Φ u u') := by
  refine ⟨prod_preserves_property Φ B.lattice_span B'.lattice_span, ?_, fun a => ?_, ⟨fun z => and_congr (B.ker.1 _) (B'.ker.1 _), fun a h => ?_⟩,
    fun z n hn h => ?_⟩
  · obtain ⟨n, Λ₁, f, le, T⟩ := B.proj_comp_distrib
    obtain ⟨n', h_frobenius_comp, f', le', T'⟩ := B'.proj_comp_distrib
    exact ⟨n * n', probability_x Φ Λ₁ h_frobenius_comp, _, fun w hw => (mem_adjoin_iff_coeff_in_O Φ).2 ⟨le hw.1, le' hw.2⟩, product_of_bilinear_sections Φ finProdFinEquiv.symm T T'⟩
  · obtain ⟨z, hz⟩ := B.mvpoly_eq_sum_monomials_from_support a.1
    obtain ⟨z', hz'⟩ := B'.mvpoly_eq_sum_monomials_from_support a.2
    refine ⟨Φ.symm (z, z'), ?_⟩
    rw [mem_prod_base_add_subgroup, Φ.apply_symm_apply]
    exact ⟨hz, hz'⟩
  · rw [mem_prod_base_add_subgroup, map_zero] at h
    exact Prod.ext (B.ker.2 _ h.1) (B'.ker.2 _ h.2)
  · rw [mem_adjoin_iff_coeff_in_O, map_nsmul] at h
    obtain ⟨a, ha⟩ := B.tor (Φ z).1 n hn h.1
    obtain ⟨a', ha'⟩ := B'.tor (Φ z).2 n hn h.2
    exact ⟨(a, a'), ha, ha'⟩

theorem prod_exists_combined_section {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g) (Fin g) ℂ} {H' : Matrix (Fin g') (Fin g') ℂ}
    {y : G → I → Q} {y' : G' → I' → Q} (s : graded_system e Λ u H y) (s' : graded_system e Λ' u' H' y') :
    ∃ H₂, graded_system e (probability_x Φ Λ Λ') (symmetric_poly_homogeneous Φ u u') H₂ fun p => to_function (y p.1) (y' p.2) := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g) (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).1 :=
    ⟨LinearMap.toMatrix' ((LinearMap.fst ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N : Matrix (Fin g') (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).2 :=
    ⟨LinearMap.toMatrix' ((LinearMap.snd ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  exact ⟨_, hermitian_pair_additive (hermitian_structure_map (Λ := probability_x Φ Λ Λ') (u := symmetric_poly_homogeneous Φ u u') s N (fun l hl => by rw [hN]; exact hl.1) Prod.fst
      fun z a h => by rw [hN]; exact h.1)
    (hermitian_structure_map (Λ := probability_x Φ Λ Λ') (u := symmetric_poly_homogeneous Φ u u') s' N' (fun l hl => by rw [hN']; exact hl.2) Prod.snd
      fun z a h => by rw [hN']; exact h.2)⟩

end theta_abelian_variety_heights.P.hermitian_structure_product_properties
