import Proofs.symplectic_intertwining
import Proofs.local_trivialization_compatibility
import Proofs.lattice_matrix_kernel
import Proofs.abelian_variety_torsion
import Proofs.integer_matrix_props

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.polarization_and_intertwining_lift
open Matrix vanishing_ideal_cone_geometry ring_automorphism_lifting.K generic_point_structure galois_stabilizer_arithmetic axiom_bundle lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Module
open matrix_quadratic_form_bounds (fin_g_coproduct)
variable {K M : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l h : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {α : Type} [Fintype α] [DecidableEq α] {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
  {v : (Fin g → ℂ) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} {t : (α → ℚ) →+ axiom_bundle.main_structure_unitary_approximation_setup A}

variable (P j v t) in
structure polarization_data_polarization_and_intertwining_lift : Prop where
  lin : P * j.map Complex.ofReal = Complex.I • P
  inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ)
  ker : ∀ z, v z = 0 → ∃ m : α → ℤ, z = P *ᵥ fun i => (m i : ℂ)
  tor : ∀ q, valuation_ring_structure.map A e rfl (t q) = v (P *ᵥ fun i => (q i : ℂ))
  exp : ∀ U (s : Fin g → _) (u : _ →+ low_rank_decomposition_circuit_complexity_encoding_3 A e), schematization_data (U := U) s u → ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z)
  card : Fintype.card α = g + g

omit [DecidableEq α] in
theorem polarization_rational_basis (b : abelian_module_periodicity_structure A X π) (y : polarization_data_polarization_and_intertwining_lift P j v t) : ∃ (T : pair_of_rational_vectors (Fin g) ≃ₗ[ℚ] (α → ℚ)) (N : Matrix _ _ ℂ),
    ∀ a, π a = t (T a) ∧ (P *ᵥ fun i => (T a i : ℂ)) = N *ᵥ affine_transform X.Ω (replace_form a) := by
  obtain ⟨j', tr, hπ⟩ := b.and_of_pred
  obtain ⟨U, s, u, N, x, -, hj⟩ := tr.exp
  obtain ⟨T₀, h₀⟩ := y.exp U s u x
  have w : ∀ a, v ((T₀ * N) *ᵥ affine_transform X.Ω (replace_form a)) = valuation_ring_structure.map A e rfl (π a) := fun a => by
    rw [hπ, hj, h₀, mulVec_mulVec]
  have key : ∀ a, ∃ q : α → ℚ, (P *ᵥ fun i => (q i : ℂ)) = (T₀ * N) *ᵥ affine_transform X.Ω (replace_form a) := fun a => by
    obtain ⟨d, d0, hd⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨m, m0, hm⟩ := b.ker.2
    obtain ⟨z, hz⟩ := y.ker ((m * d) • (T₀ * N) *ᵥ affine_transform X.Ω (replace_form a)) (by
      rw [map_nsmul, w, ← map_nsmul, ← map_nsmul, mul_smul, hm _ hd, map_zero])
    have n : ((m * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero m0 d0)
    refine ⟨fun i => z i / (m * d : ℕ), smul_right_injective _ n ?_⟩
    beta_reduce
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, hz, ← mulVec_smul]
    congr 1
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, mul_div_cancel₀ _ n]
  choose T hT using key
  have add : ∀ a a', T (a + a') = T a + T a' := fun a a' => by
    have : (fun i => (T (a + a') i : ℝ)) = fun i => ((T a + T a') i : ℝ) := y.inj (by
      simp only [Complex.ofReal_ratCast, Pi.add_apply, Rat.cast_add, Complex.ofReal_add]
      rw [hT, ← Pi.add_def, mulVec_add, hT, hT, ← mulVec_add]
      congr 1
      ext i
      simp [affine_transform, replace_form, ring_automorphism_lifting.K.cast_to_complex, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      ring)
    exact funext fun i => Rat.cast_injective (congrFun this i)
  let T' := (AddMonoidHom.mk' T add).toRatLinearMap
  have p : ∀ a, π a = t (T' a) := fun a => map_injective_for_fields A e rfl (by rw [← w, y.tor]; exact congrArg v (hT a).symm)
  refine ⟨T'.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 fun a o => ?_) (by simp [y.card]), _,
    fun a => ⟨p a, hT a⟩⟩
  obtain ⟨a, rfl⟩ := co.surjective a
  rw [co.map_eq_zero_iff]
  ext i
  by_contra n
  have : (2 * a i)⁻¹ • co a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := b.ker.1 (by rw [AddMonoidHom.mem_ker, p, map_smul, o, smul_zero, map_zero])
  rw [← map_smul, co_mem_lattice_iff_int] at this
  obtain ⟨m, hm⟩ := this
  exact pair_of_fin2 n _ (congrFun hm i)

theorem index_type_constructor [NumberField K] [NumberField M] (restricted_product_properties_main : restricted_product_properties) {W : matrix_quadratic_form_bounds.valuation_ring_structure h} {φ : Fin 8 → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
    (z : good_data_structure_galois_lattice_torsion X π W φ l) {k : matrix_quadratic_form_bounds.matrix_bound_from_data.field_structure_def} (L : graded_system (complex_torus_lattice.lie_algebra_slice_axioms_bundle k) α) (y : polarization_data_polarization_and_intertwining_lift P L.j v t) (hh : h = 4 * Fintype.card α)
    (γ : complex_torus_lattice.lie_algebra_slice_axioms_bundle k → stabilizer_of_intermediate_field K) (hγ : ∀ σ x, e ((γ σ).1 x) = σ.1 (e x)) (torus_section : ∀ σ, morphism_data_spectral_diophantine_framework ε π φ (γ σ))
    (law : ∀ σ (N : ℕ+) (m m' : α → ℤ), γ σ • t (fun i => m i / N) = t (fun i => m' i / N) →
      decode_index N (L.ρ σ) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)) : nested_sum_type_x k L := by
  obtain ⟨T, N₀, hT⟩ := polarization_rational_basis z.sc_iterate_predicate y
  obtain ⟨c, θ, ex_mem_degree_sum, lw⟩ := z.ad_equiv_t_scalar_action
  let ψ (i : Fin 8) := LinearMap.toMatrix' (T.toLinearMap ∘ₗ φ i ∘ₗ co.toLinearMap)
  obtain ⟨D, norm_quotient_bound, g_function_construction⟩ := almost_complex_lattice_automorphic.T_structure.exists_n_smul_is_integer_matrix (of fun (p : Fin 8 × α) k => ψ p.1 p.2 k)
  obtain ⟨B, hB⟩ := g_function_construction.ex
  have D' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 norm_quotient_bound.ne'
  obtain ⟨f, hf⟩ : ∃ f : Fin 8 → Matrix α (fin_g_coproduct h) ℤ, ∀ i x, integer_matrix_cocycle ℚ (f i) *ᵥ x = T (φ i (co ((D : ℚ) • x))) :=
    ⟨fun i => of fun a k => B (i, a) k, fun i x => by
      have : integer_matrix_cocycle ℚ (of fun a k => B (i, a) k) = (D : ℚ) • ψ i := by ext a k; exact congrFun (congrFun hB (i, a)) k
      rw [this, smul_mulVec, ← mulVec_smul, LinearMap.toMatrix'_mulVec]; rfl⟩
  clear hB g_function_construction
  obtain ⟨S, hS⟩ : ∃ S : Matrix (fin_g_coproduct g) α ℚ, ∀ i x, co ((S * integer_matrix_cocycle ℚ (f i)) *ᵥ x) = φ i (co x) :=
    ⟨LinearMap.toMatrix' ((D : ℚ)⁻¹ • (co.symm.toLinearMap ∘ₗ T.symm.toLinearMap)), fun i x => by
      rw [← mulVec_mulVec, hf, LinearMap.toMatrix'_mulVec]
      simp [smul_smul, D']⟩
  refine ⟨h, W, Sᵀ * J (Fin g) ℚ * S, f, hh, z.sg, ?_, ?_, fun i => ?_, fun σ => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · exact quadratic_form_entry fun x x' => by simpa only [← co_formula, hS] using z.iso.sum (co x) (co x')
  · obtain ⟨N, hN⟩ := z.iso.lin i
    exact linear_map_preserves_reduction z.sg y.lin y.inj (N := N₀ * N) (D := D) fun x => by rw [hf, (hT _).2, hN, complex_embedding_polarization_and_intertwining_lift, mulVec_mulVec _ N₀]
  choose! U hU using lw _ (torus_section σ)
  obtain ⟨u, mk, hu⟩ := log_val_sum_bound ex_mem_degree_sum (hγ σ) U (fun N n => (hU N n).1) fun N N' n d a m => z.low _ fun i => by
    rw [map_sub, map_sub, ← (hU N (ne_zero_of_dvd_ne_zero n d)).2 a m, ← (hU N' n).2 a (integer_valued_sequences.up d m), sub_self]
  obtain ⟨V, hV⟩ := lift restricted_product_properties_main mk
  refine ⟨V, ⟨u, mk, hV⟩, fun i => growth_estimate hV fun N x => law σ N _ _ ?_⟩
  have := (hU N N.2.ne').2 _ (scaled_rational_vector_in_lattice dvd_rfl N.2.ne' (D • x)) i
  have s : ∀ x : fin_g_coproduct h → ℤ, π (φ i (co fun k => ((D • x) k : ℚ) / (N : ℕ))) = t fun k => (f i *ᵥ x) k / N := fun x => by
    have : (fun k => ((D • x) k : ℚ) / (N : ℕ)) = (D : ℚ) • fun k => (x k : ℚ) / (N : ℕ) := by
      ext k; simp [mul_div_assoc]
    rw [(hT _).1, this, ← hf, ← matrix_vec_mul_div_commute]
  rw [← hu N N.2.ne', ← matrix_vec_mul_div_commute, mulVec_smul] at this
  exact ((congrArg (γ σ • ·) (s x)).symm.trans this).trans (s _)

theorem field [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : axiom_bundle.dim A = g) : ∃ k : matrix_quadratic_form_bounds.matrix_bound_from_data.field_structure_def, FiniteDimensional ℚ k ∧
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * 16 * finrank ℚ K ∧ (∀ x : K, e x ∈ k) ∧
      ∀ γ : stabilizer_of_intermediate_field K, (∀ x, e x ∈ k → γ.1 x = x) → lattice_reindexing_linear_maps.finite_cover_structure.lie_algebra_slice_axioms_bundle A ε γ := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ := discriminant_bound_number_field.root_of_unity_extension (K := K) (by norm_num) one
  have z_sub_x_ne_zero : 8 ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A z_sub_x_ne_zero
  obtain ⟨K₂, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := discriminant_bound_number_field.torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le₁)) fin (d ▸ (vanishing_ideal_cone_geometry.summand_weight _ A _ z_sub_x_ne_zero).2.le)
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  have q := (K₂.equivMap e.toRatAlgHom).toLinearEquiv
  refine ⟨K₂.map e.toRatAlgHom, q.finiteDimensional, ?_, fun x => ⟨x, le₂ (le₁ x.2), rfl⟩, fun γ f => ?_⟩
  · rw [← q.finrank_eq, mul_assoc, mul_comm 16]
    exact neg_log_V2_weight.trans (Nat.mul_le_mul_left _ neg_log_V1_weight)
  have f' : ∀ x ∈ K₂, γ.1 x = x := fun x m => f x ⟨x, m, rfl⟩
  exact ⟨(h_spec_map_comp ⟨γ.1, fun x m => f' x (le₂ m)⟩).1 f', f' _ (le₂ hζ)⟩

end complex_torus_lattice.P.polarization_and_intertwining_lift
