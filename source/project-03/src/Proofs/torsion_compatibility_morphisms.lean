import Proofs.matrix_intertwining_equiv

namespace matrix_quadratic_forms

open Matrix galois_stabilizer_spec lattice_reindexing_linear_maps.galois_lattice_torsion CategoryTheory

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g g' : ℕ}

abbrev is_isomorphism_of_additive_map (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B) : Prop := kz_exponential_property.alg_pullback_condition (A := pair_to_fin2 A) (B := pair_to_fin2 B) φ

private theorem phi_component_injective : Function.Injective (tree_truncation_data.map A e rfl : main_structure_unitary_approximation_setup A →+ _) := kz_exponential_property.map_injective_for_fields (pair_to_fin2 A) e rfl

namespace abelian_variety_multiplicative_structure

private theorem equiv_between_generators (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure B e g') {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}
    (h : is_isomorphism_of_additive_map φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, tree_truncation_data.map A e rfl P = F.exp z →
      tree_truncation_data.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := equiv_isomorphism_implies_matrix_intertwining (A := pair_to_fin2 A) (B := pair_to_fin2 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
    ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩
  exact ⟨T, fun P z p => (kz_exponential_property.local_term_lattice_bound.ext_map_commutes_with_iso h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_map_indexed [NumberField K] (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B, is_isomorphism_of_additive_map φ ∧
      ∀ P z, tree_truncation_data.map A e rfl P = F.exp z → tree_truncation_data.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact equivariant_map_from_kernel_containment (A := pair_to_fin2 A) (B := pair_to_fin2 B) (u := F.exp) (u' := F'.exp)
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩ k

variable (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure B e g) {a a' : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} {φ φ' : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B}

def torsion_compatibility (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B) (a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem period_relation_implies_torsion_compat_torsion_compatibility_morphisms_2 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, tree_truncation_data.map A e rfl P = F.exp z → tree_truncation_data.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : torsion_compatibility F F' φ a :=
  fun q => phi_component_injective (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem torsion_relation_gives_compatible_map [NumberField K] (h : intertwining_matrix F.complex F'.complex a) :
    ∃ φ, is_isomorphism_of_additive_map φ ∧ torsion_compatibility F F' φ a := by
  obtain ⟨T, hT⟩ := (equivalence_via_complex_matrix_factorization F.period_complex F'.period_complex).1 h
  obtain ⟨φ, p, k⟩ := exists_map_indexed F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, period_relation_implies_torsion_compat_torsion_compatibility_morphisms_2 F F' hT k⟩

theorem compatible_map_gives_torsion_relation (h : is_isomorphism_of_additive_map φ) : ∃ a, intertwining_matrix F.complex F'.complex a ∧ torsion_compatibility F F' φ a := by
  obtain ⟨T, k⟩ := equiv_between_generators F F' h
  choose c hc using fun l : frobenius_energy_measure g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (equivalence_via_complex_matrix_factorization F.period_complex F'.period_complex).2 ⟨T, hT⟩, period_relation_implies_torsion_compat_torsion_compatibility_morphisms_2 F F' hT k⟩

theorem finite_order_element_is_torsion_image {P : main_structure_unitary_approximation_setup A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : frobenius_energy_measure g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.schematization_data_2.surj (tree_truncation_data.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, phi_component_injective (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem torsion_equiv_iff_torsion_agreement (h : torsion_compatibility F F' φ a) (h' : torsion_compatibility F F' φ' a') (s : stabilizer_of_intermediate_field K) :
    galois_theta_compatibility (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : frobenius_energy_measure g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (N : ℚ) (m : frobenius_energy_measure g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ) (N : ℕ+) (m : frobenius_energy_measure g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → modular_ring_type)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) modular_ring_type), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : frobenius_energy_measure g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → modular_ring_type)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → modular_ring_type) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.frobenius_action s N m n).2 (funext hn).symm, h, h', div, div, F'.frobenius_action, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem inverse_maps_compose_to_identity {b : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ} {ψ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup A} (p : is_isomorphism_of_additive_map φ)
    (q : is_isomorphism_of_additive_map ψ) (h : torsion_compatibility F F' φ a) (k : torsion_compatibility F' F ψ b) (one : b * a = 1) (P : main_structure_unitary_approximation_setup A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (equivariant_map_unique_on_torsion (q.comp p) (kz_exponential_property.identity_map_is_finite_rank _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.finite_order_element_is_torsion_image t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end abelian_variety_multiplicative_structure

open abelian_variety_multiplicative_structure in
theorem motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.torsion_relation_gives_compatible_map F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.compatible_map_gives_torsion_relation F' (kz_exponential_property.galois_pullback_actions.galois_equivariance_of_morphism p s)
    exact ⟨a', l', (torsion_equiv_iff_torsion_agreement h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.torsion_relation_gives_compatible_map F (a := b) (by
    rw [intertwining_matrix, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : stabilizer_of_intermediate_field K) P, φ (s • P) = s • φ P := fun s P => by
    have := equivariant_map_unique_on_torsion (kz_exponential_property.galois_pullback_actions.galois_equivariance_of_morphism p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.finite_order_element_is_torsion_image t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (torsion_equiv_iff_torsion_agreement h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := inverse_maps_compose_to_identity p q h k left
  have two := inverse_maps_compose_to_identity q p k h right
  have isRat_smul : ∀ (s : stabilizer_of_intermediate_field K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := kz_exponential_property.structure_dominance_transitive_closure.galois_morphism_induces_map (A := pair_to_fin2 A) (B := pair_to_fin2 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := kz_exponential_property.structure_dominance_transitive_closure.galois_morphism_induces_map (A := pair_to_fin2 B) (B := pair_to_fin2 A) (φ := ψ) ⟨q, isRat_smul⟩
  refine ⟨⟨f, f', kz_exponential_property.structure_dominance_transitive_closure.away_ring_hom_ext (A := pair_to_fin2 A) (B := pair_to_fin2 A) fun P => ?_,
    kz_exponential_property.structure_dominance_transitive_closure.away_ring_hom_ext (A := pair_to_fin2 B) (B := pair_to_fin2 B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end matrix_quadratic_forms
