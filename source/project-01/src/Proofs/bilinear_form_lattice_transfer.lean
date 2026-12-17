import Proofs.eight_fold_decomposition_transfer

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main

namespace bilinear_form_lattice_transfer

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def bilinear_form_subgroup {g k : ℕ} (X : shimura_data_matrix_quadratic_forms g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.equivariant_ratio_condition σ q.1 q.2}
    (let ⟨a', h⟩ := main_implication_height_approximation_main main_result_74 g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.equivariant_ratio_condition σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact implication_chain_10 main_result_74 (main_implication_height_approximation_main main_result_74) (implies_main_property_height_approximation_main main_result_74) g k Γ X σ _ _ _ _ hx hy

theorem mem_bilinear_form_subgroup_iff {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ bilinear_form_subgroup X σ ↔ X.equivariant_ratio_condition σ q.1 q.2 :=
  Iff.rfl

theorem torsion_free_quotient_element (X : shimura_data_matrix_quadratic_forms g k Γ) (a : pair_of_rational_vectors (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : shimura_data_matrix_quadratic_forms g k Γ} {W : shimura_data_matrix_quadratic_forms G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem hom_preserves_lattice (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.lattice_from_period_matrix_abelian_variety_classification) : χ.real x ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  obtain ⟨a, ha, rfl⟩ := (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization (X := W)).1 h
  exact (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization (X := X)).2 ⟨χ.bounded_degree_polynomial_representation_height_integrality_etal a, χ.lattice a ha, (χ.real_replace_form_eq a).symm⟩

theorem action_fixed_sum_preserved (σ : Γ) (a : Fin 8 → pair_of_rational_vectors (Fin g))
    (h : ∀ i, X.action σ (a i : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i) : pair_of_rational_vectors (Fin G)) : pair_of_rational_vectors (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i) : pair_of_rational_vectors (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem relation_preserved_under_map_bilinear_form_lattice_transfer (hs : eight_fold_decomposition ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.equivariant_ratio_condition σ b b') :
    X.equivariant_ratio_condition σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => main_implication_height_approximation_main main_result_74 _ _ _ X σ (a i)
  have un := implies_main_property_height_approximation_main main_result_74
  have hW : W.equivariant_ratio_condition σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := mem_bilinear_form_subgroup_iff.1 (sum_mem fun i _ =>
      mem_bilinear_form_subgroup_iff.2 (log_integral_estimates.inner_product_preservation (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ bilinear_form_subgroup W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.equivariant_ratio_condition σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := mem_bilinear_form_subgroup_iff.1 (sum_mem fun i _ => zsmul_mem (mem_bilinear_form_subgroup_iff.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ bilinear_form_subgroup X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := hom_preserves_lattice χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem specialization_lifts_to_W (hs : eight_fold_decomposition ψ χ i₀) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (h : torsion_fixed_by_galois X e) : torsion_fixed_by_galois W e := by
  intro n n₀
  let v : Bool × Fin G → pair_of_rational_vectors (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.bounded_degree_polynomial_representation_height_integrality_etal (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => torsion_free_quotient_element X (a q.1 q.2)
  obtain ⟨Z, morphism_evaluation_at_points⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : pair_of_rational_vectors (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine action_fixed_sum_preserved σ _ fun i => morphism_evaluation_at_points σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := integral_lattice_valuation.membership_via_pair_embedding.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem prime_property_lifts_to_W (hs : eight_fold_decomposition ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.action_trivial_mod_p σ p) :
    W.action_trivial_mod_p σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.bounded_degree_polynomial_representation_height_integrality_etal c
  choose m m₀ hm using fun i => torsion_free_quotient_element X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i) : pair_of_rational_vectors (Fin G)) : pair_of_rational_vectors (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i) : pair_of_rational_vectors (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : pair_of_rational_vectors (Fin g)) : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = (u • a i : pair_of_rational_vectors (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (a i) : pair_of_rational_vectors (Fin G)) = ∑ i, (ψ i).bounded_degree_polynomial_representation_height_integrality_etal (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, action_fixed_sum_preserved σ _ fix]

end bilinear_form_lattice_transfer

theorem main_result_83 : bilinear_form_lattice_transfer := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => bilinear_form_lattice_transfer.specialization_lifts_to_W hs, fun _ =>
    ⟨fun _ _ => bilinear_form_lattice_transfer.relation_preserved_under_map_bilinear_form_lattice_transfer hs _, fun _ hp => bilinear_form_lattice_transfer.prime_property_lifts_to_W hs hp⟩⟩

end matrix_quadratic_forms_2.field_jacobian_criterion_main
