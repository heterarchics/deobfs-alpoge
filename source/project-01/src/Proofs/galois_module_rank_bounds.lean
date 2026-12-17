import Proofs.galois_descent_vanishing
import Proofs.alg_independence_and_alg_hom_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
theorem linear_indep_power_basis_with_galois_coords [IsAlgClosed Ω] (K : IntermediateField dual_algebraic_closure_Q Ω) (η : Fin N → Ω) [FiniteDimensional K (adjoin K (range η))] {ρ : Ω}
    (m : ρ ∈ K) (n : ρ ≠ 0) : ∃ (c : Fin N → dual_algebraic_closure_Q) (β : Fin (finrank K (adjoin K (range η))) → Ω),
    LinearIndependent K (fun i : Fin (finrank K (adjoin K (range η))) => (∑ l, c l • η l) ^ (i : ℕ)) ∧
      ∀ g ∈ adjoin K (range η), ∃ t : _ → K, g = ∑ i, (t i : Ω) * β i ∧ ∀ i, ∃ (J : Type) (_ : Fintype J) (τ : J → Ω ≃ₐ[K] Ω),
        (t i : Ω) = ∑ j, τ j (g * (ρ * ∑ l, c l • η l) ^ (i : ℕ)) := by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  obtain ⟨y, hy, ext⟩ : ∃ y : Fin N → adjoin K (range η), (∀ l, (y l : Ω) = η l) ∧
      ∀ φ ψ : adjoin K (range η) →ₐ[K] Ω, φ ∘ y = ψ ∘ y → φ = ψ :=
    ⟨fun l => ⟨η l, subset_adjoin _ _ (mem_range_self l)⟩, fun _ => rfl, fun φ ψ h =>
      IntermediateField.adjoin_algHom_ext K (by rintro _ ⟨l, rfl⟩; exact congrFun h l)⟩
  generalize adjoin K (range η) = L at *
  obtain ⟨c, hc⟩ := separation_valuation_existence (k := dual_algebraic_closure_Q) (range fun φ : L →ₐ[K] Ω => φ ∘ y) (finite_range _)
  have e : ∀ φ : L →ₐ[K] Ω, φ (∑ l, algebraMap dual_algebraic_closure_Q K (c l) • y l) = ∑ l, c l • φ (y l) := fun φ => by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (map_smul φ _ _).trans (algebraMap_smul K _ _)
  have e0 := e L.val
  simp only [IntermediateField.coe_val, hy] at e0
  have li := linearIndependent_pow (K := K) (∑ l, algebraMap dual_algebraic_closure_Q K (c l) • y l)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq K _).1 ((Field.primitive_element_iff_algHom_eq_of_eval' K Ω
    (fun _ => IsAlgClosed.splits _) _).2 fun φ ψ h => ext φ ψ (hc ⟨φ, rfl⟩ ⟨ψ, rfl⟩ ((e φ).symm.trans (h.trans (e ψ)))))] at li
  generalize ∑ l, algebraMap dual_algebraic_closure_Q K (c l) • y l = θ at li e0
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank K L)) K L, ∀ i, (b i : Ω) = (ρ * θ) ^ (i : ℕ) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (li.units_smul fun i => Units.mk0 (⟨ρ, m⟩ : K)
      (fun k => n (congrArg Subtype.val k)) ^ (i : ℕ)) (by simp), fun i => by
      simp [basisOfLinearIndependentOfCardEqFinrank', Units.smul_def, mul_pow, Algebra.smul_def]⟩
  refine ⟨c, fun i => b.traceDual i, ?_, fun g hg => ⟨b.traceDual.repr ⟨g, hg⟩, ?_, fun i => ?_⟩⟩
  · simpa [Function.comp_def, e0] using li.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · simpa [Algebra.smul_def] using congrArg Subtype.val (b.traceDual.sum_repr ⟨g, hg⟩).symm
  · choose τ hτ using fun σ : L →ₐ[K] Ω => equiv_of_same_kernel ((transcendence_degree_comap_rename L.val fun _ : Unit => ⟨g, hg⟩ * b i).trans (transcendence_degree_comap_rename σ _).symm)
    refine ⟨_, inferInstance, τ, ?_⟩
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← e0, ← hb]
    exact (trace_eq_sum_embeddings (K := K) (L := L) Ω).trans (Finset.sum_congr rfl fun σ _ => (congrFun (hτ σ) ()).symm)
theorem predicate_preserved_under_algebraic_equiv {ξ : Fin N → Ω} {D : ℕ} {a : Ω} (h : lattice_reindexing_linear_maps dual_algebraic_closure_Q ξ D a) (τ : Ω ≃ₐ[adjoin dual_algebraic_closure_Q (range ξ)] Ω) : lattice_reindexing_linear_maps dual_algebraic_closure_Q ξ D (τ a) := by
  intro O hO
  obtain ⟨w, kronecker_delta_index, period_matrix_col0, period_matrix_col1⟩ := valuation_factor_extraction (O.comap (τ : Ω →+* Ω)) ξ a D (h _ fun c =>
    (congrArg (· ∈ O) (τ.commutes (algebraMap dual_algebraic_closure_Q _ c))).mpr (hO c))
  have : τ w = w ∧ O.valuation w ≤ max 1 (value_group_of_family O ξ) := by
    rcases period_matrix_col0 with rfl | ⟨j, rfl⟩
    · simp
    · exact ⟨τ.commutes ⟨_, subset_adjoin _ _ (mem_range_self j)⟩, le_max_of_le_right (valuation_le_sup_weight O ξ j)⟩
  refine le_trans ((valuation_div_membership O (pow_ne_zero D kronecker_delta_index)).2 ?_) ((map_pow _ _ _).trans_le (pow_le_pow_left' this.2 D))
  simpa [this.1, div_eq_mul_inv] using period_matrix_col1
theorem module_rank_upper_lower_bound [IsAlgClosed Ω] {ξ η : Fin N → Ω} (i : period_lift_condition ξ)
    [FiniteDimensional (adjoin dual_algebraic_closure_Q (range ξ)) (adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η))] {r : poly_q N} {D : ℕ}
    (r1 : r.totalDegree ≤ D) (r2 : aeval ξ r ≠ 0) (real_inequality_convexity : ∀ l, lattice_reindexing_linear_maps dual_algebraic_closure_Q ξ D (aeval ξ r * η l)) {a : ℕ}
    (ha : finrank (adjoin dual_algebraic_closure_Q (range ξ)) (adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η)) = a) (p q : ℕ) :
    (a * (p + N).choose N : ℕ) ≤ Module.rank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p a) ∧
      Module.rank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q) ≤ (a * (p + D * q + D * a + N).choose N : ℕ) := by
  have lift_affine_point := aeval_in_subring_valuation_bounds_and_evaluation (F := adjoin dual_algebraic_closure_Q (range ξ)) fun l => subset_adjoin _ _ (mem_range_self (f := ξ) l)
  obtain ⟨c, β, li, H⟩ := linear_indep_power_basis_with_galois_coords _ η (lift_affine_point r) r2
  subst ha
  have theta_equiv : ∑ l, c l • η l = aeval η (∑ l, c l • X l : poly_q N) := by simp
  have h_total_degree_5 : (∑ l, c l • X l : poly_q N).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X l).le
  have hr : ∀ (B : poly_q N) q, B.totalDegree ≤ q → lattice_reindexing_linear_maps dual_algebraic_closure_Q ξ (D * q) (aeval ξ r ^ q * aeval η B) := fun B q hB O hO => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (bounded_degree_aeval η hB O hO)).trans ((mul_pow _ _ _).ge.trans (pow_le_pow_left' ?_ q))
    have := bounded_degree_aeval ξ r1 O hO
    rw [mul_max, mul_one]
    refine max_le this (Finset.sup_induction (p := fun x => O.valuation (aeval ξ r) * x ≤ max 1 (value_group_of_family O ξ) ^ D)
      ((mul_zero _).trans_le zero_le') (fun a x b y => ?_) fun l _ =>
      (map_mul _ _ _).ge.trans (real_inequality_convexity l O hO))
    rcases le_total a b with k | k <;> simpa [k]
  refine ⟨?_, ?_⟩
  · have l1 : LinearIndependent dual_algebraic_closure_Q fun m : Fin N →₀ ℕ => (⟨_, lift_affine_point (monomial m 1)⟩ : adjoin dual_algebraic_closure_Q (range ξ)) :=
      .of_comp (adjoin dual_algebraic_closure_Q (range ξ)).val.toLinearMap ((basisMonomials (Fin N) dual_algebraic_closure_Q).linearIndependent.map'
        (aeval ξ : poly_q N →ₐ[dual_algebraic_closure_Q] Ω).toLinearMap (LinearMap.ker_eq_bot.2 i))
    have sum_type_cardinality_bound := linearIndependent_smul (l1.comp (Subtype.val : ((Finset.range (p + 1)).biUnion fun j =>
      (Finset.univ : Finset (Fin N)).finsuppAntidiag j) → _) Subtype.val_injective) li
    refine le_trans ?_ ((rank_span sum_type_cardinality_bound).ge.trans (Submodule.rank_mono (Submodule.span_mono ?_)))
    · rw [Cardinal.mk_range_eq _ sum_type_cardinality_bound.injective, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (binomial_le_finsupp_antidiag_card N p)
    · rintro _ ⟨⟨⟨m, hm⟩, j⟩, rfl⟩
      obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 hm
      refine ⟨monomial m 1, (∑ l, c l • X l) ^ (j : ℕ), (totalDegree_monomial_le _ _).trans ?_,
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul j.2.le h_total_degree_5).trans_eq (mul_one _)), by rw [map_pow, ← theta_equiv]; rfl⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (Finset.mem_finsuppAntidiag.1 s2).1.trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 s1))
  · refine le_trans (Submodule.rank_mono (Submodule.span_le.2 ?_)) (rank_bound_spanned_by_evaluated_polys ξ (fun j => β j / aeval ξ r ^ q) _)
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have m1 : ∀ P : poly_q N, aeval ξ P ∈ adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η) := fun P =>
      IntermediateField.algebraMap_mem _ (⟨aeval ξ P, lift_affine_point P⟩ : adjoin dual_algebraic_closure_Q (range ξ))
    have rho_inv_mul_eq_one : aeval η B ∈ (adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η)).restrictScalars dual_algebraic_closure_Q := aeval_in_subring_valuation_bounds_and_evaluation (fun l =>
      (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).2 (subset_adjoin _ _ (mem_range_self l))) B
    obtain ⟨t, t1, t2⟩ := H (aeval ξ A * (aeval ξ r ^ q * aeval η B)) (mul_mem (m1 A)
      (mul_mem (pow_mem (m1 r) q) ((IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).1 rho_inv_mul_eq_one)))
    rw [mul_left_comm, mul_comm, ← eq_div_iff (pow_ne_zero q r2), Finset.sum_div] at t1
    rw [t1]
    refine sum_mem fun j _ => Submodule.subset_span ?_
    obtain ⟨J, _, τ, e⟩ := t2 j
    refine (adjoin_element_bounded_degree_polynomial i (t j).2 fun O hO => ?_).imp fun Q k => ⟨j, k.1, by rw [k.2, mul_div_assoc]⟩
    rw [e]
    refine O.valuation.map_sum_le fun s _ => predicate_preserved_under_algebraic_equiv (fun O hO => ?_) _ O hO
    rw [map_mul, map_mul, pow_add, pow_add, mul_pow, theta_equiv, ← map_pow (aeval η)]
    exact mul_le_mul' (mul_le_mul' (bounded_degree_aeval ξ hA O hO) (hr B q hB O hO)) ((hr _ j ((totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ h_total_degree_5).trans_eq (mul_one _))) O hO).trans
        (pow_le_pow_right' (le_max_left _ _) (Nat.mul_le_mul_left _ j.2.le)))
theorem quartic_identity_implies_hilbert_irreducibility (int : zilber_pink_proof) : hilbert_irreducibility_property_algebraic_independence_heights_3_2 := fun N => by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), fun T S Ω' _ _ index_map_x η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[dual_algebraic_closure_Q] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q index_map_x η' p q) = finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q (φ ∘ index_map_x) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule dual_algebraic_closure_Q Ω => finrank dual_algebraic_closure_Q U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_composition_aeval_homogeneous_representation, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, polynomial_data_structure dual_algebraic_closure_Q (φ ∘ index_map_x) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ index_map_x = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_is_algebraic_12 : ∀ s, polynomial_data_structure dual_algebraic_closure_Q ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [alg_indep_at_element ξ l, al l]
  obtain ⟨r, r1, r2, real_inequality_convexity, -⟩ := int T S Ω _ Sum.inl 1 h d t h_is_algebraic_12 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finite_dimensional_bound_over_subfield (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_is_algebraic_12) (adjoin dual_algebraic_closure_Q (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (threshold_count ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := module_rank_upper_lower_bound (η := η) i r1 r2 (fun l => real_inequality_convexity (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := submodule_power_mul h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith

end height_chain_conjectures.K
