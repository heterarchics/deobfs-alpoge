import Proofs.effective_nullstellensatz_induction
import Proofs.prime_ideal_divisibility_tools
set_option autoImplicit false

open MvPolynomial IsLocalRing
namespace ideal_saturation_main_theorems.F
theorem implication_chain_effective_nullstellensatz_implication_chain_3 : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step → prime_ideal_restriction_property → bounded_degree_factorization_effective_nullstellensatz_implication_chain := by
  intro o r_log_bound fourier_coefficient N n K _ _ O π I is_discrete_valuation_ring_of_valuation_powers join_adjoin_refinement sum_is_type_fn st hom h_sum_identity P ⟨hP, _, le, ⟨l, hl⟩, e, a, ha⟩ m
  have morphism_lift_with_section : I.IsPrime := by
    obtain ⟨Q, p, q, -⟩ := sum_is_type_fn.integral K (RingHom.id K)
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (exponential_map_posdef N K) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at q
    exact (show Q = I from (Ideal.ext q).trans st) ▸ p
  have log_cubed_bound := r_log_bound N n K O π I is_discrete_valuation_ring_of_valuation_powers join_adjoin_refinement sum_is_type_fn st hom h_sum_identity
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = I.comap (MvPolynomial.map O.subtype) := ⟨_, rfl⟩
  have h_aux_4 : ∀ p, p ∈ J ↔ MvPolynomial.map O.subtype p ∈ I := fun p => left_kernel_of_one_minus_eps ▸ Iff.rfl
  have h_j_is_prime : J.IsPrime := left_kernel_of_one_minus_eps ▸ Ideal.comap_isPrime _ I
  beta_reduce at log_cubed_bound
  rw [← left_kernel_of_one_minus_eps] at log_cubed_bound le ha ⊢
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have capped_dyadic_ratio : ∀ j, G j ∈ J := fun j => hG.le (Submodule.subset_span ⟨j, rfl⟩)
  have gp : ∀ p, eval₂ ((algebraMap (exponential_map_posdef N O) P.ResidueField).comp C) (algebraMap (exponential_map_posdef N O) P.ResidueField ∘ X) p = 0 ↔ p ∈ P := fun p => by
    rw [← eval₂_comp_left, eval₂_eta, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨ι, κ, h, h1, h2⟩ := log_cubed_bound q G hG _ _ _ ⟨fun z => hl (Ideal.algebraMap_residueField_eq_zero.1 (congrFun z l)), fun f u => (gp f).2 (le (Ideal.mem_sup_left (hG.le u)))⟩
  replace h2 := mt (gp _).2 h2
  have quadratic_form_value_digit_decomposition_quadratic_forms : ∀ e, X l ^ e ∉ P := fun e u => hl (hP.mem_of_pow_mem e u)
  have hr : ∀ r : O, residue O r = 0 ↔ π ∣ r := fun r => by rw [residue_eq_zero_iff, join_adjoin_refinement.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine prime_ideal_divisibility_tools.from_avg join_adjoin_refinement (Subtype.val : {i // i ∉ Set.range κ} → Fin N) (fun u => morphism_lift_with_section.ne_top (I.eq_top_of_isUnit_mem ((h_aux_4 _).1 u) ?_)) le hl (fun U u => ?_) (fun L _ φ i F => ?_) m
  · rw [map_C]
    exact (IsUnit.mk0 (O.subtype π) fun z => join_adjoin_refinement.ne_zero (Subtype.ext z)).map C
  · have sj := MvPolynomial.map_surjective (σ := Fin N) (residue O) residue_surjective
    have kronecker_2 : RingHom.ker (MvPolynomial.map (σ := Fin N) (residue O)) ≤ P := fun f z => le (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ((C_dvd_iff_map_hom_eq_zero _ π hr f).2 z)))
    have action_end : ∀ f, MvPolynomial.map (residue O) f ∈ P.map (MvPolynomial.map (residue O)) → f ∈ P := fun f v => sup_le le_rfl kronecker_2 ((Ideal.comap_map_of_surjective _ sj P).le v)
    refine (C_dvd_iff_map_hom_eq_zero _ π hr U).2 (fourier_coefficient N _ _ (fun j => MvPolynomial.map (residue O) (G (ι j))) κ _ (Ideal.map_isPrime_of_surjective sj kronecker_2)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_map_of_mem _ (le (Ideal.mem_sup_left (capped_dyadic_ratio _))))) (fun v => h2 (P.mul_mem_left h (action_end _ (prime_ideal_divisibility_tools.map_commutes_with_prime_ideal_divisibility_tools (residue O) G ι κ ▸ v))))
      (fun f v => ?_) _ (by rw [← map_rename]; exact Ideal.mem_map_of_mem _ u))
    obtain ⟨f, rfl⟩ := sj f
    obtain ⟨r, w⟩ := (ha l).2.2 f (action_end f v) l
    obtain ⟨b, box_power, _, c1, e1⟩ := Submodule.mem_sup.1 w
    refine ⟨MvPolynomial.map (residue O) (h * (X l ^ r * a l)), fun z => (hP.mem_or_mem (action_end _ z)).elim (fun z => h2 (P.mul_mem_right _ z)) fun z => (hP.mem_or_mem z).elim (quadratic_form_value_digit_decomposition_quadratic_forms r)
      fun z => quadratic_form_value_digit_decomposition_quadratic_forms e (by simpa using P.add_mem (ha l).2.1 z), ?_⟩
    rw [← map_mul, mul_assoc, mul_assoc, ← e1, mul_add, map_add, (C_dvd_iff_map_hom_eq_zero _ π hr _).1 ((Ideal.mem_span_singleton.1 c1).mul_left h), add_zero]
    exact (Ideal.span_le (I := (gen fun j => MvPolynomial.map (residue O) (G (ι j))).comap (MvPolynomial.map (residue O)))).2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩)
      ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (G ∘ ι)))).2 (Set.range_subset_iff.2 h1) (hG.ge box_power))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* L, ψ.comp O.subtype = φ := ⟨IsFractionRing.lift i, RingHom.ext fun c => IsFractionRing.lift_algebraMap i c⟩
  have mm : ∀ p : exponential_map_posdef N O, MvPolynomial.map φ p = MvPolynomial.map ψ (MvPolynomial.map O.subtype p) := fun p => by rw [MvPolynomial.map_map, hψ]
  have _i : CharZero L := charZero_of_injective_ringHom ψ.injective
  obtain ⟨Q, hQ, mQ, -⟩ := sum_is_type_fn.integral L ψ
  have pointwise_subset_of_family_eq : I.map (MvPolynomial.map ψ) ≤ J.map (MvPolynomial.map φ) := Ideal.map_le_iff_le_comap.2 fun p u => by
    obtain ⟨d, c, d0, e⟩ := prime_ideal_divisibility_tools.den O.subtype (fun z => by
      obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective O z
      have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) m
      exact ⟨a, b, this, mul_div_cancel₀ _ this⟩) p
    have v := Ideal.mem_map_of_mem (MvPolynomial.map φ) ((h_aux_4 c).2 (e ▸ I.mul_mem_left _ u))
    rw [mm, ← e, map_mul] at v
    exact (Ideal.unit_mul_mem_iff_mem _ (((IsUnit.mk0 _ d0).map C).map (MvPolynomial.map ψ))).1 v
  rcases prime_ideal_divisibility_tools.adjoin_algebraic_of_algebraically_independent o.derivation_axioms_2 (fun j => MvPolynomial.map φ (G (ι j))) κ Q (fun j => (mQ _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (by rw [mm]; exact Ideal.mem_map_of_mem _ ((h_aux_4 _).1 (capped_dyadic_ratio _)))⟩) (fun u => by
    obtain ⟨r, w⟩ := (mQ _).1 u l
    rw [prime_ideal_divisibility_tools.map_commutes_with_prime_ideal_divisibility_tools, ← map_X φ, ← map_pow, ← map_mul, mm] at w
    exact (hP.mem_or_mem (le (Ideal.mem_sup_left ((h_aux_4 _).2 (prime_ideal_divisibility_tools.flat ψ I w))))).elim (quadratic_form_value_digit_decomposition_quadratic_forms r) fun z => h2 (P.mul_mem_left h z)) F with u | ⟨u, u0, c, v⟩
  · exact ((mQ _).1 u l).imp fun _ w => .inl (pointwise_subset_of_family_eq w)
  · exact ((mQ _).1 v l).imp fun _ w => .inr ⟨u, u0, c, pointwise_subset_of_family_eq w⟩
end ideal_saturation_main_theorems.F
