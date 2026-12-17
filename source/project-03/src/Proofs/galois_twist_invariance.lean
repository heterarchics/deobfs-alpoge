module
public import Proofs.valuation_submodule

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open IntermediateField Module valuation_derivation_degree.V char_p_frobenius_coefficients

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsGalois F k] [CharZero F]

private def twist_property_by_galois_equiv (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : place_type_measure_minkowski_constructions k L) : place_type_measure_minkowski_constructions k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem twist_property_eval_eq (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : place_type_measure_minkowski_constructions k L) (f : L) :
    (twist_property_by_galois_equiv φ s hφ P).valuation_log_val f = P.valuation_log_val (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem separable_conjugate_negation {x : L} (hx : dual_separation_condition k x) (P : place_type_measure_minkowski_constructions k L) :
    valuation_via_derivation k x P = -P.valuation_log_val (dual_derivation k x P.u) := by
  have h := tangent_vector_chain_rule hx (underlying_element_is_tangent_vector P) x
  rw [differential_at_tangent_vector_of_unit hx] at h
  have ha : dual_derivation k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : dual_derivation k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.valuation_log_val h
  rw [P.valuation_mul_brunn_minkowski_lattice ha hb, ← map_one (algebraMap k L), P.valuation_base_field_trivial] at e
  rw [valuation_via_derivation]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem separable_conjugate_commutes_with_automorphism {x : K} (hsep : dual_separation_condition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    dual_derivation k (algebraMap K L x) (φ f) = φ (dual_derivation k (algebraMap K L x) f) := by
  set d := dual_derivation k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, differential_at_tangent_vector_of_unit hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (derivation_is_scalar_multiple_of_tangent hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem twisted_property_invariant_on_separable {x : K} (hsep : dual_separation_condition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : place_type_measure_minkowski_constructions k L) :
    valuation_via_derivation k (algebraMap K L x) (twist_property_by_galois_equiv φ s hφ P) = valuation_via_derivation k (algebraMap K L x) P := by
  set P' := twist_property_by_galois_equiv φ s hφ P
  have hd : dual_derivation k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using differential_at_tangent_vector_of_unit hsep
  have hu : P.valuation_log_val (φ P'.u) = 1 := P'.valuation_uniformizer_properties.2.1
  rw [separable_conjugate_negation hsep, separable_conjugate_negation hsep, twist_property_eval_eq, ← separable_conjugate_commutes_with_automorphism hsep φ s hφ, place_type_measure_minkowski_constructions.valuation_log_val, place_type_measure_minkowski_constructions.valuation_log_val,
    (derivation_of_unit_nonzero_val hd P hu).2]

theorem galois_preserves_power_submodule {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ def_zsmul_submodule k (algebraMap K L x) n) : φ u ∈ def_zsmul_submodule k (algebraMap K L x) n := by
  have hsep := transcendental_implies_valuation_condition k L hx
  rw [def_zsmul_submodule, mem_bounded_iff_valuation_bound] at hu ⊢
  intro P
  have h := hu (twist_property_by_galois_equiv φ s hφ P)
  rwa [Finsupp.smul_apply, eq_char_p_frobenius_coefficients hsep, twisted_property_invariant_on_separable hsep, ← eq_char_p_frobenius_coefficients hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem power_submodule_span_characterization {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (degree_submodule F k L x n : Set K)) = def_zsmul_submodule k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := galois_action_on_extension F K k L
  exact galois_stable_submodule_is_spanned_by_base hact _ fun s _ hu => galois_preserves_power_submodule hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem power_submodule_finite_dimensional {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (degree_submodule F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (degree_submodule F k L x n)
  have hli : LinearIndependent F ((degree_submodule F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := linear_independent_preserved_under_algebraMap k L hli
  have : FiniteDimensional k (def_zsmul_submodule k (algebraMap K L x) n) := divisor_module_finite_dimensional _
  let v : _ → def_zsmul_submodule k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have boolean_component_weight : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := boolean_component_weight.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem power_submodule_rank_formula {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus_2 k L) :
    finrank F (degree_submodule F k L x n) = (2 * n - 1) * (genus_2 k L - 1) := by
  have h := module_finrank_formula (transcendental_implies_valuation_condition k L hx) hn hg
  rw [← power_submodule_span_characterization k L hx n, finrank_span_image_eq_finrank k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ genus_2 k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem span_transfer_over_algebra_map {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = degree_submodule F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = def_zsmul_submodule k (algebraMap K L x) n := by
  rw [← power_submodule_span_characterization k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
