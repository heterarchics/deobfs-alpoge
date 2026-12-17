import Proofs.galois_stabilizer_arithmetic
import Proofs.matrix_block_identity
import Proofs.uniform_torsion_galois
import Proofs.galois_stabilizing_extension
import Proofs.lattice_theta_galois
import Proofs.finite_set_fixes_point
import Proofs.galois_frame_torsion

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M L : field_structure_def} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem existence_of_number_field_model {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (t : periodicity_data_structure A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : field_structure_def) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      abelian_module_periodicity_structure A X π ∧ X.Ω = Ω ∧ ∀ a, valuation_ring_structure.map A e rfl (π a) = j (replace_form a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := axiom_bundle.valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  have inj : Function.Injective io := axiom_bundle.map_injective_for_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : low_rank_decomposition_circuit_complexity_encoding_3 A e} (q : n • y = 0) : ∃ P, io P = y :=
    axiom_bundle.torsion_element_lifts_kz_exponential_property (axiom_bundle.conclusion_implies_final summand_weight) rfl z q
  have tor : ∀ {n} {a : pair_of_rational_vectors (Fin g)}, n • a ∈ growth_condition_transcendence_degree_bounds_6 _ → (m * n) • j (replace_form a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (scalar_mul_lattice_membership_equiv.2 ha)
  choose π₀ hπ using fun a : pair_of_rational_vectors (Fin g) => show ∃ y, io y = j (lattice_to_real_span_hom g a) by
    obtain ⟨n, n0, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (replace_form a) := hπ
  have fx (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (low_rank_decomposition_circuit_complexity_encoding_3 A e) :=
    { toFun σ := (conjugate_clm A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (by
        change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
        simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification])
      map_mul' σ τ := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (by
        change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.additive_spec_hom_left_component =
          axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (τ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component
        simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification]) }
  have gl_integral_lift (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (ν : stabilizer_of_intermediate_field K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := axiom_bundle.valuation_ring_structure.ext (by
    change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification e ≫ _ =
      axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification e ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (ν.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ _
    rw [← Category.assoc, ← Category.assoc, axiom_bundle.zero_sum_existence.spectrum_map_comp, axiom_bundle.zero_sum_existence.spectrum_map_comp]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, ex_mem_degree_sum, lc, hΦ⟩ := J.galois_module_structure_galois_lattice_decomposition.up_composition_law (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.mvpoly_eq_sum_monomials_from_support _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := axiom_bundle.finite_set_fixes_point_proof P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := ring_aut_extends_to_group_action e (fx σ)
      rw [gl_integral_lift σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_from_valuations (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((ex_mem_degree_sum.ex r).trans (hε r).symm)
  have implies_4 (γ : stabilizer_of_intermediate_field M) (σ : stabilizer_of_intermediate_field K) (q : σ.1 = γ.1) (a a' : pair_of_rational_vectors (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := field_aut_extension_to_complex e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, gl_integral_lift _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := uniform_torsion_fixed_property_galois_stabilizer_arithmetic_3 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.galois_representability_from_torsion_condition ex_mem_degree_sum c0 lc ⟨max m' (max m 2), ?_⟩, ex_mem_degree_sum⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, implies_4, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, sum_type_cardinality_bound⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine implies_4 γ (project_x le γ) rfl a a (axiom_bundle.valuation_ring_structure.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ sum_type_cardinality_bound (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg axiom_bundle.valuation_ring_structure.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact lattice_membership_iff_rational_lattice.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, theta_nonvanishing_bound, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.mvpoly_eq_sum_monomials_from_support (io y)
    obtain ⟨a, rfl⟩ := torsion_free_lattice_embedding theta_nonvanishing_bound.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem matrix_column_identity_galois_lattice_torsion (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    affine_transform Ω (lattice_span (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, ring_automorphism_lifting.K.affine_transform]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem existence_of_abelian_variety_with_torsion {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ valuation_ring_structure A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : axiom_bundle.dim A = g) (x : schematization_data (U := U) t u) (s : symmetric_positive_definite_imaginary Ω) (theta_nonvanishing_bound : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : field_structure_def) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), abelian_module_periodicity_structure A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ ∧ ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => algebraic_element_in_range_theta_function_analytic_lattice e (x := ex t)
    (let _ := e.toAlgebra; (approximation_hypotheses_valuation_definitions.ex_rational_is_algebraic t).tower_top algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ affine_transform Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ fiber_structure g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := mem_lattice_iff_exists_index.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← matrix_column_identity_galois_lattice_torsion]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := existence_of_number_field_model (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← matrix_column_identity_galois_lattice_torsion, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, theta_nonvanishing_bound, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => axiom_bundle.map_injective_for_fields A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (lattice_membership_iff_rational_lattice.2 z)]

end lattice_reindexing_linear_maps.finite_cover_structure

end
