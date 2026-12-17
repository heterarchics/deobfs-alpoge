import Proofs.linear_map_extension_2
import Proofs.lattice_theta_galois
import Proofs.alg_closure_galois_stabilizer

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice
open galois_stabilizer_arithmetic hiding algebraic_closure_Q_galois_stabilizer_arithmetic
open algebraic_closure_rationals (algebraic_closure_Q_galois_stabilizer_arithmetic)
open scoped InnerProductSpace
noncomputable section
namespace lattice_reindexing_linear_maps

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}
section
variable (q : n ≃ n')

def flat_energy (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def linear_map_precompose_q : pair_of_rational_vectors n' →ₗ[ℚ] pair_of_rational_vectors n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_vec_inverse_left (a : V n) : flat_energy q (flat_energy q.symm a) = a := by ext <;> simp [flat_energy]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_lattice_inverse_left (a : pair_of_rational_vectors n) : linear_map_precompose_q q (linear_map_precompose_q q.symm a) = a := by ext <;> simp [linear_map_precompose_q]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_maps_lattice_into {a : pair_of_rational_vectors n'} (h : a ∈ integer_lattice_vanishing_ideal_cone_geometry n') : linear_map_precompose_q q a ∈ integer_lattice_vanishing_ideal_cone_geometry n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sym_preserved_under_reindex (a b : V n') : sym (flat_energy q a) (flat_energy q b) = sym a b := by
  simp only [sym, flat_energy, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem inner_preserved_under_reindex (a b : pair_of_rational_vectors n') : alternating_dot_product (linear_map_precompose_q q a) (linear_map_precompose_q q b) = alternating_dot_product a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem weight_mul_additive (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem eigenvalue_submatrix_reindex (Ω : Matrix n' n' ℂ) (a : V n') : affine_transform (Ω.submatrix q q) (flat_energy q a) = affine_transform Ω a ∘ q :=
  congrArg (· + embed_real_to_complex_complex_exponential_fundamentals a.2 ∘ q) (weight_mul_additive q Ω (embed_real_to_complex_complex_exponential_fundamentals a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem dot_product_submatrix_reindex (Ω : Matrix n' n' ℂ) (a : V n') :
    embed_real_to_complex_complex_exponential_fundamentals (flat_energy q a).1 ⬝ᵥ affine_transform (Ω.submatrix q q) (flat_energy q a) = embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a := by
  rw [eigenvalue_submatrix_reindex]
  exact comp_equiv_dotProduct_comp_equiv (embed_real_to_complex_complex_exponential_fundamentals a.1) (affine_transform Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem quadratic_form_submatrix_reindex (Ω : Matrix n' n' ℂ) (a : V n') : gaussian_lattice_product (Ω.submatrix q q) (flat_energy q a) = gaussian_lattice_product Ω a := by
  rw [gaussian_lattice_product, gaussian_lattice_product, dot_product_submatrix_reindex, eigenvalue_submatrix_reindex]
  congr 1
  unfold ring_automorphism_lifting.K.scaled_width_nnreal
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (affine_transform Ω a ∘ q)) (weight_mul_additive q Ω fun i => (l i : ℂ))

theorem property_preserved_under_submatrix (h : symmetric_positive_definite_imaginary Ω') : symmetric_positive_definite_imaginary (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem analyticity_preserved_under_submatrix {F : V n' → ℂ} (h : poly_degree_bound_structure Ω' (integer_lattice_vanishing_ideal_cone_geometry n') F) :
    poly_degree_bound_structure (Ω'.submatrix q q) (integer_lattice_vanishing_ideal_cone_geometry n) fun a => F (flat_energy q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = flat_energy q x := ⟨_, (reindex_vec_inverse_left q a).symm⟩
    have := reindex_vec_inverse_left q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, dot_product_submatrix_reindex, f2]
    rw [eigenvalue_submatrix_reindex]
    congr 2
    funext i
    simp
  · refine (s _ (reindex_maps_lattice_into q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (flat_energy q.symm a)
    simp only [alg_ev_map, Pi.smul_apply] at this ⊢
    rw [← this, ← sym_preserved_under_reindex q.symm]
    rfl

end

theorem galois_descent_main_lattice_reindexing_linear_maps (h : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ Ω' F, symmetric_positive_definite_imaginary Ω' ∧ poly_degree_bound_structure Ω' (integer_lattice_vanishing_ideal_cone_geometry n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n, (∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry n, U l ∈ integer_lattice_vanishing_ideal_cone_geometry n) ∧ ∀ a, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n →
      σ (gaussian_lattice_product Ω (replace_form a)) = F (replace_form (U a)) ∧
        ∀ b, N • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → σ (ex (alternating_dot_product a b : ℚ)) = ex (alternating_dot_product (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := sigma_decomposition_and_lattice.J.existence_of_lattice_preserving_map (property_preserved_under_submatrix q.symm h) σ
  refine ⟨_, _, property_preserved_under_submatrix q s, analyticity_preserved_under_submatrix q f, fun N hN => ?_⟩
  obtain ⟨U, u1, primrec_snd_unpair⟩ := k N hN
  have m : ∀ a, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → N • linear_map_precompose_q q.symm a ∈ integer_lattice_vanishing_ideal_cone_geometry _ := fun a ha => by
    rw [← map_nsmul]
    exact reindex_maps_lattice_into _ ha
  refine ⟨linear_map_precompose_q q ∘ₗ U ∘ₗ linear_map_precompose_q q.symm, fun l hl => reindex_maps_lattice_into _ (u1 _ (reindex_maps_lattice_into _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← quadratic_form_submatrix_reindex q.symm]
    refine (primrec_snd_unpair _ (m a ha)).1.trans (congrArg F ?_)
    exact (reindex_vec_inverse_left q.symm _).symm
  · rw [← inner_preserved_under_reindex q.symm, (primrec_snd_unpair _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, inner_preserved_under_reindex]

theorem torsion_implies_finiteness {c : ℂ} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)}
    (h : eigenform_compatibility_structure e Ω c ε θ) (k : sigma_decomposition_and_lattice.Lw ε θ Φ)
    (u : ∃ m, ∀ g : stabilizer_of_intermediate_field M, exists_large_prime_power_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    galois_representation_structure_sigma_decomposition_and_lattice ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (nonvanishing_bilinear_form h 0).choose_spec
  refine ⟨fun r hr => theta_function_axiomatization.map_of_injective_2 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.sc_nnreal] using linear_form_preservation h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).trans (by simp))
  obtain ⟨σ, hσ⟩ := ring_hom_factors_through_galois e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, parametric_hypotheses_imply_cardinality_bound⟩ := galois_descent_main_lattice_reindexing_linear_maps h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (parametric_hypotheses_imply_cardinality_bound N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.sc_nnreal, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end lattice_reindexing_linear_maps

end
