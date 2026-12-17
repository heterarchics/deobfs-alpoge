import Proofs.padic_norm_galois_stabilizer
import Proofs.embedding_separation_bound

namespace galois_stabilizer_arithmetic.padic_norm_roots_of_unity

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def p_power_of_unity_roots (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem root_of_unity_norm_one_padic_norm_roots_of_unity {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) : ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem distinct_roots_of_unity_separated_padic_norm_roots_of_unity {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) (h' : ξ ^ N = 1)
    (kernel_nonzero : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := root_of_unity_norm_one_padic_norm_roots_of_unity hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => kernel_nonzero ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have reduction_coordinate_height_dichotomy : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact norm_add_lt_of_lt_padic_norm_bounds_and_embeddings (by rwa [norm_mul, root_of_unity_norm_one_padic_norm_roots_of_unity hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have z_sub_x_ne_zero := norm_finset_sum_lt_padic_norm_bounds_and_embeddings (Finset.range N) one_pos fun i _ => reduction_coordinate_height_dichotomy i
  rw [Finset.sum_sub_distrib, h7] at z_sub_x_ne_zero
  exact hN (norm_nat_lt_one_iff_dvd.1 (by simpa using z_sub_x_ne_zero))

theorem approximate_root_of_unity_padic_norm_roots_of_unity {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (h : ‖x ^ N - 1‖ < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ ‖x - ζ‖ < 1 := by
  by_contra h1
  have hm : (X ^ N - C 1 : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C 1 hN
  have h2 := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm x
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
  rw [h2] at h
  refine absurd h (not_lt.2 (Multiset.prod_induction (fun y : PadicAlgCl p => 1 ≤ ‖y‖) _
    (fun a b ha hb => ?_) (by simp) fun a ha => ?_))
  · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨ζ, h3, rfl⟩ := Multiset.mem_map.1 ha
    have h4 := (mem_roots hm.ne_zero).1 h3
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h4
    exact not_lt.1 fun h5 => h1 ⟨ζ, h4, h5⟩

theorem norm_realized_in_base_field_padic_norm_roots_of_unity (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (p_power_of_unity_roots p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin hx
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : FiniteDimensional E (adjoin E (T : Set (PadicAlgCl p))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  generalize hL : adjoin E (T : Set (PadicAlgCl p)) = L at *
  have group_morphism_eq_of_hom_eq := algHom_ext_of_eq_adjoin E (K := PadicAlgCl p) hL.symm
  have hsub : (T : Set (PadicAlgCl p)) ⊆ L := hL ▸ subset_adjoin E _
  have iso : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : L), ‖σ y‖ = ‖(y : PadicAlgCl p)‖ := by
    intro σ y
    have h1 := minpoly.algHom_eq (σ.restrictScalars ℚ_[p]) σ.injective y
    have h2 := minpoly.algHom_eq (L.val.restrictScalars ℚ_[p]) L.val.injective y
    exact congrArg spectralValue (h1.trans h2.symm)
  let M : Submonoid L :=
    { carrier := {y | ∃ N, ¬ p ∣ N ∧ y ^ N = 1}
      one_mem' := ⟨1, hp.out.not_dvd_one, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨N, h1, h2⟩ ⟨N', h3, h4⟩
        refine ⟨N * N', fun h => (hp.out.dvd_mul.1 h).elim h1 h3, ?_⟩
        rw [mul_pow, pow_mul, h2, mul_comm N, pow_mul, h4, one_pow, one_pow, one_mul] }
  have hM : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : M), ‖σ y‖ = 1 := by
    rintro σ ⟨y, N, h1, h2⟩
    exact root_of_unity_norm_one_padic_norm_roots_of_unity h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := character_sum_coefficient_bound_padic_norm_bounds_and_embeddings (fun σ : L →ₐ[E] PadicAlgCl p => (σ : L →* PadicAlgCl p).comp M.subtype)
    le_rfl (fun σ y => (hM σ y).le) (fun σ τ kernel_nonzero => ?_) _ Finset.univ (fun σ => σ ⟨x, hx⟩) ‖x‖ rfl
    (fun y => ?_) L.val (Finset.mem_univ _)
  · simp at this
  · by_contra h1
    refine kernel_nonzero (group_morphism_eq_of_hom_eq fun t ht => ?_)
    obtain ⟨N, h2, h3⟩ := hT ht
    have h4 : (⟨t, hsub ht⟩ : L) ^ N = 1 := Subtype.ext h3
    by_contra h5
    refine h1 ⟨⟨⟨t, hsub ht⟩, N, h2, h4⟩, ?_⟩
    rw [one_mul]
    have reduction_coordinate_height_dichotomy : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact distinct_roots_of_unity_separated_padic_norm_roots_of_unity h2 (reduction_coordinate_height_dichotomy σ) (reduction_coordinate_height_dichotomy τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (norm_finset_sum_le_padic_norm_bounds_and_embeddings _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem norm_realized_via_ring_hom {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p) {a : PadicAlgCl p}
    (ha : a ∈ adjoin ℚ_[p] (Set.range ι)) : ∃ w, ‖a‖ = ‖ι w‖ := by
  have h1 : ∀ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q ∈ ι.fieldRange.topologicalClosure := by
    intro q
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => ?_
    exact ι.fieldRange.le_topologicalClosure ⟨r, by simp⟩
  have h2 : a ∈ closure (Set.range ι) :=
    (adjoin_le_iff (T := ι.fieldRange.topologicalClosure.toIntermediateField h1)).2
      ι.fieldRange.le_topologicalClosure ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h2 _ (norm_pos_iff.2 h0)
  exact ⟨w, (norm_eq_of_norm_sub_lt (by rwa [dist_eq_norm] at hw)).symm⟩

theorem padic_norm_property_padic_norm_roots_of_unity : padic_norm_property_galois_stabilizer_arithmetic := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (p_power_of_unity_roots p) by
    obtain ⟨a, ha⟩ := norm_realized_in_base_field_padic_norm_roots_of_unity E h
    obtain ⟨w, hw⟩ := norm_realized_via_ring_hom ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (p_power_of_unity_roots p)), mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic x) = γ (e x) := fun x => φ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic x
  let g : stabilizer_of_intermediate_field k := ⟨(φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, reduction_coordinate_height_dichotomy, h7, -, z_sub_x_ne_zero⟩ := exists_N_with_torsion_property (e.comp (algebraMap ℚ⟮x⟯ algebraic_closure_Q_galois_stabilizer_arithmetic))
    obtain ⟨ζ, h_sub_ne_zero, eval_sum_result⟩ := approximate_root_of_unity_padic_norm_roots_of_unity reduction_coordinate_height_dichotomy (z_sub_x_ne_zero ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace eval_sum_result : ‖e x - ζ‖ < 1 := eval_sum_result
    have hd_one_one := norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings ((iso _).trans_lt eval_sum_result) eval_sum_result
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, h_sub_ne_zero⟩), sub_sub_sub_cancel_right] at hd_one_one
  · exact norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings ((iso _).trans_lt h5) h5

end galois_stabilizer_arithmetic.padic_norm_roots_of_unity
