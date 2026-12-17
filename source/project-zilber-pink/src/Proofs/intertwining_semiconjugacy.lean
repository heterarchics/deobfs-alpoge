import Proofs.integral_matrix_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}

theorem bounded_set_injective_finite_coloring {Y : Type} {b : ℕ} {S : Y → Prop} (h : transfer_structure_embedding_tower_proportionality b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem mem_lie_iff_algebra_map {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem commutativity_in_opaque_subsets {a b : matrix_over g ℚ} (p : a ∈ trivial_at_other_places U ρ i) (q : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) : a * b = b * a := commute_with_adjoin_element p q
theorem submodule_extension_structure.identity_in_set (h : submodule_extension_structure y U ρ τ i) : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : matrix_over g K}
theorem intertwining_equiv_over_extension {ρ₁ ρ₂ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} : (∀ x ∈ U, φ * semiconj_map K (ρ₁ x) = semiconj_map K (ρ₂ x) * φ) ↔
    ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, φ * block_embed ρ₁ K x = block_embed ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ block_embed ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ block_embed ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [representation_to_matrix_rational, representation_to_matrix_rational]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [representation_to_matrix_rational, representation_to_matrix_rational] at this⟩
theorem action_membership {S : Submodule K (matrix_over g K)} (h : ∀ x ∈ U, semiconj_map K (ρ x) ∈ S) : ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, block_embed ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (block_embed ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (representation_to_matrix_rational ρ K x)).mpr (h x m))
theorem intertwiner_property.mul (p : intertwiner_property c₂ c₃ ψ) (q : intertwiner_property c₁ c₂ φ) : intertwiner_property c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem intertwiner_property.action_preserves_membership {u : (matrix_over g K)ˣ} (p : intertwiner_property c₁ c₂ u.1) : intertwiner_property c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def semiconj_submodule : Submodule K (matrix_over g K) where
  carrier := {φ | intertwiner_property c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem intertwiner_property.semiconj_map {φ : matrix_over g ℚ} (p : intertwiner_property c₁ c₂ φ) : intertwiner_property c₁ c₂ (semiconj_map K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (integer_matrix_properties.semiconj_map K), fun x m => SemiconjBy.map (p.2 x m) (integer_matrix_properties.semiconj_map K)⟩
theorem intertwiner_property.closure_transfer_across_spans (p : intertwiner_property c₁ c₂ φ) : φ ∈ Submodule.span K (integer_matrix_properties.semiconj_map K '' (semiconj_submodule c₁ c₂ ℚ)) := span_dual_characterization.2 fun f =>
  ⟨fun x m => (right_mul_map_phi_commutes f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (map_mul_coe_commute f _ φ)),
    fun x m => (right_mul_map_phi_commutes f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (map_mul_coe_commute f _ φ))⟩
theorem algebraic_conditions.lift_zero_mem (z : algebraic_conditions U ρ τ i) : φ ∈ A_j_is_valid_bound K (trivial_at_other_places U ρ i) ↔ ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, φ * semiconj_map K b = semiconj_map K b * φ :=
  ⟨fun h b m => commute_with_adjoin_element h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, commutativity_in_opaque_subsets p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.centralizing_element_in_base_change fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem algebraic_conditions.e_is (z : algebraic_conditions U ρ τ i) (h : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) : φ ∈ is_idempotent_adjoint_compatible (A_j_is_valid_bound K (trivial_at_other_places U ρ i)) ↔
    (∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U K, φ * block_embed ρ K x = block_embed ρ K x * φ) ∧ ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, φ * semiconj_map K b = semiconj_map K b * φ :=
  ⟨fun p => ⟨intertwining_equiv_over_extension.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.lift_zero_mem.1 p.1⟩, fun p => ⟨z.lift_zero_mem.2 p.2, fun _ m => commute_with_adjoin_element m (Set.forall_mem_image.2 fun _ q => (adjoin_image_in_subalgebra
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (intertwining_equiv_over_extension.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem semiconj_equivalence : Equivalence fun c₁ c₂ : compatible_data y U ρ i => ∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [intertwiner_property]⟩, fun ⟨_, p⟩ => ⟨_, p.action_preserves_membership⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem intertwiner_property.digit_weighted_with_piecewise_gamma (z : algebraic_conditions U ρ τ i) {φ : matrix_over g ℚ} (p : intertwiner_property c₁ c₂ φ) : intertwiner_property c₂ c₁ (digit_weighted_with_piecewise_gamma φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((symplectic_conjugate_intertwine (p.1 x m) (symplectic_conjugate_fixed_iff.1 (c₁.re.2.2.2.1 x m).1)
    (symplectic_conjugate_fixed_iff.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => valuation_involutive b ▸ symplectic_conjugate_intertwine (p.2 _ (z.inverse_jacobian_column b m).2)
      (c₁.en _ (z.inverse_jacobian_column b m).2).2 (c₂.en _ (z.inverse_jacobian_column b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : matrix_over g ℚ_[l]}
theorem compatible_data.conjugate_map_identity (c : compatible_data y U ρ i) {b} (m : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) : semiconj_map ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * semiconj_map _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem compatible_data.equiv_rho_conjugation_formula (c : compatible_data y U ρ i) {x} (m : x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l]) :
    block_embed c.ρ' _ x = (c.V l).1 * block_embed ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.commutation_with_action l _ (c.commutation_with_action l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem equiv_intertwining_iff_comm : intertwiner_property c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], n * block_embed ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    block_embed ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, n * semiconj_map _ b = semiconj_map _ b * n :=
  and_congr (intertwining_equiv_over_extension.trans (forall₂_congr fun x m => by rw [c₁.equiv_rho_conjugation_formula m, c₂.equiv_rho_conjugation_formula m, mem_lie_iff_algebra_map]))
    (forall₂_congr fun b m => by rw [c₁.conjugate_map_identity m, c₂.conjugate_map_identity m, mem_lie_iff_algebra_map])
theorem adjoin_membership_iff_intertwining (z : algebraic_conditions U ρ τ i) (h : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) : intertwiner_property c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ is_idempotent_adjoint_compatible (A_j_is_valid_bound ℚ_[l] (trivial_at_other_places U ρ i)) :=
  (equiv_intertwining_iff_comm.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.commutation_with_action l x m).1.1, fun p x m => p _ (c.commutation_with_action l x m).1.2⟩)).trans
      (z.e_is h).symm
theorem compatible_data.equiv_gamma_in_lie_algebra (z : algebraic_conditions U ρ τ i) (c : compatible_data y U ρ i) : semiconj_map ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ A_j_is_valid_bound _ (trivial_at_other_places U ρ i) ∧
    (c.V l)⁻¹.1 * semiconj_map ℚ_[l] c.γ.1 ∈ A_j_is_valid_bound _ (trivial_at_other_places U ρ i) :=
  ⟨z.lift_zero_mem.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.lift_zero_mem.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.conjugate_map_identity m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem compatible_data.mapped_G_satisfies_condition (c : compatible_data y U ρ i) {b} (m : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => embedding_rat_injective (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine intertwining_equiv_over_extension.2 (fun x p => ?_) x p
  rw [c.conjugate_map_identity m, c.equiv_rho_conjugation_formula p, mem_lie_iff_algebra_map]
  exact intertwining_equiv_over_extension.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.commutation_with_action 2 x p).1.2)
theorem intertwiner_property.e_is (z : algebraic_conditions U ρ τ i) (h : i ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) {K : Type} [Field K] [CharZero K] {d j : matrix_over g K} (p : intertwiner_property c c d)
    (q : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, integer_matrix_properties.semiconj_map K (c.γ.1 * b * c.γ⁻¹.1) * j = j * integer_matrix_properties.semiconj_map K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.closure_transfer_across_spans
  have k := (adjoin_membership_iff_intertwining (c := c) (n := (c.V 2)⁻¹.1 * integer_matrix_properties.semiconj_map _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using intertwiner_property.semiconj_map ℚ_[2] m)
  have e : integer_matrix_properties.semiconj_map _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * integer_matrix_properties.semiconj_map _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * integer_matrix_properties.semiconj_map _ c.γ.1)) (k.2 _ (c.equiv_gamma_in_lie_algebra z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change integer_matrix_properties.semiconj_map K r * j = j * integer_matrix_properties.semiconj_map K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    embedding_rat_injective (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end almost_complex_lattice_automorphic.integer_matrix_properties
