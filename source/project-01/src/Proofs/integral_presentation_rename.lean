module

public import Proofs.integral_closure_bound
public import Proofs.mv_poly_height_bounds
public import Proofs.resultant_discriminant_integral
public import Proofs.poly_height_coefficient_bounds
public import Proofs.subalgebra_spanning_integral

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound.integral_closure_bound_exists

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype bounded_height_framework_2.bounded_integral_presentation height_bounds_and_integral_closure

section Gauss
variable {σ : Type}

theorem coeff_divisibility_by_minimal_n (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn exists_orthogonal_nilpotent_element m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with min_fac_def
  have n_prime_positive : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have n_prime_lt_n : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have h_fourth_component_4 : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have H_product_rule : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, h_fourth_component_4, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have h_map_algebra : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp H_product_rule with zero_character_bounded_denominator | moller_character_formula
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr zero_character_bounded_denominator
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, h_map_algebra]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have sep_poly_cond : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk main_result_q_submodule_and_formal_series d' h
      exact exists_orthogonal_nilpotent_element (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' n_prime_lt_n q' b d _ hc' hd' n_prime_positive sep_poly_cond m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr moller_character_formula
    refine absurd ?_ (exists_orthogonal_nilpotent_element n' n_prime_positive n_prime_lt_n d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← h_map_algebra, ← map_mul, hd, hn', Nat.cast_mul, h_map_algebra]; ring

theorem exists_bounded_denominator (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := clear_denominators_mv_polynomial_height_bounds_and_integral_closure c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk main_result_q_submodule_and_formal_series d' h' => Nat.find_min hex main_result_q_submodule_and_formal_series ⟨hk, d', h'⟩
  have hdvd := coeff_divisibility_by_minimal_n (Nat.find hex) q b d c h hd hn exists_orthogonal_nilpotent_element m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section approximation_condition_weighted_triple_approximation
variable {σ τ : Type}

theorem height_rename_height_degree_bounds_2 {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem degree_bound_preserved_under_rename_polynomial {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g q) :
    bounded_univariate_poly_of_mv g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact height_rename_height_degree_bounds_2 f (h.2 k)⟩

end approximation_condition_weighted_triple_approximation

private theorem integral_preserved_under_subalgebra_containment_bounded_integral_presentation {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem integral_over_adjoin_range {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (adjoin_range_bounded_integral_presentation u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  integral_preserved_under_subalgebra_containment_bounded_integral_presentation _ _ (fun z hz => by
    have hle : adjoin_range_bounded_integral_presentation u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : alg_indep_data_algebraic_independence_bounding)

def enumerate_variables : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def rename_to_fin : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def rename_from_fin : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem aeval_rename_to_fin_compat (p : MvPolynomial E.τ ℤ) : aeval (enumerate_variables E) (rename_to_fin E p) = aeval E.y p := by
  have h : enumerate_variables E ∘ equivFin E.τ = E.y := by funext i; simp [enumerate_variables]
  simp only [rename_to_fin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem aeval_rename_from_fin_compat (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (rename_from_fin E p) = aeval (enumerate_variables E) p := by
  simp only [rename_from_fin, enumerate_variables, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem eval2_rename_from_fin_compat (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (rename_from_fin E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (enumerate_variables E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_rename_from_fin_compat p

theorem eval2_rename_to_fin_compat (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (rename_to_fin E)).eval₂ (aeval (enumerate_variables E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_rename_to_fin_compat p

theorem rename_fin_roundtrip (p : MvPolynomial E.τ ℤ) : rename_from_fin E (rename_to_fin E p) = p := by
  simp [rename_from_fin, rename_to_fin, rename_rename]

theorem rename_fin_roundtrip_reverse (p : MvPolynomial (Fin (card E.τ)) ℤ) : rename_to_fin E (rename_from_fin E p) = p := by
  simp [rename_from_fin, rename_to_fin, rename_rename]

theorem map_rename_fin_roundtrip (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (rename_to_fin E)).map (rename_from_fin E) = q := by
  rw [Polynomial.map_map, show (rename_from_fin E).comp (rename_to_fin E) = RingHom.id _ from RingHom.ext rename_fin_roundtrip,
    Polynomial.map_id]

theorem map_roundtrip_eq_id (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (rename_from_fin E)).map (rename_to_fin E) = q := by
  rw [Polynomial.map_map, show (rename_to_fin E).comp (rename_from_fin E) = RingHom.id _ from RingHom.ext rename_fin_roundtrip_reverse,
    Polynomial.map_id]

theorem eval2_divisibility_transfer {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (enumerate_variables E)).toRingHom Y = 0 ↔ F.map (rename_to_fin E) ∣ q := by
  rw [← eval2_rename_from_fin_compat, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (rename_to_fin E) h
    rwa [map_roundtrip_eq_id] at this
  · intro h
    have := Polynomial.map_dvd (rename_from_fin E) h
    rwa [map_rename_fin_roundtrip] at this

def variable_inclusion_map_variable_rename_integral_element (E : alg_indep_data_algebraic_independence_bounding) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem aeval_eval2_commute_variable_rename_integral_element (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (variable_inclusion_map_variable_rename_integral_element E)).toRingHom v) =
      q.eval₂ (aeval (enumerate_variables E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (variable_inclusion_map_variable_rename_integral_element E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (variable_inclusion_map_variable_rename_integral_element E)).toRingHom = (aeval (R := ℤ) (enumerate_variables E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := variable_inclusion_map_variable_rename_integral_element E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (variable_inclusion_map_variable_rename_integral_element E i)) = enumerate_variables E := by
      funext i; simp [variable_inclusion_map_variable_rename_integral_element, enumerate_variables]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : alg_indep_data_algebraic_independence_bounding}

theorem monic_X_sub_var (i : Fin (card E.τ)) :
    bounded_univariate_poly_of_mv 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (bounded_poly_closure_properties_holds (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (coeff_bound_variable_coefficient_bound_shift i)
  · simpa using height_C_polynomial_l1_norm_height (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using coeff_bound_zero_coefficient_bound_shift (σ := Fin (card E.τ)) 1

theorem monic_X_2 : bounded_univariate_poly_of_mv 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using coeff_bound_zero_coefficient_bound_shift (σ := Fin (card E.τ)) 1
  · simpa using height_C_polynomial_l1_norm_height (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using coeff_bound_zero_coefficient_bound_shift (σ := Fin (card E.τ)) 1

theorem monic_C_var (i : Fin (card E.τ)) :
    bounded_univariate_poly_of_mv 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using coeff_bound_variable_coefficient_bound_shift i
  · simpa [Polynomial.coeff_C] using coeff_bound_zero_coefficient_bound_shift (σ := Fin (card E.τ)) 1

def extend_minimal_data (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (h_measurable_2 : F.Monic)
    (h_norm_bound_4 : bounded_univariate_poly_of_mv s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    cone_data_transcendence_cone_existence (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := variable_inclusion_map_variable_rename_integral_element E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (rename_to_fin E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (rename_to_fin E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : bounded_univariate_poly_of_mv (s + 1) (F.map (rename_to_fin E)) :=
      poly_mv_height_mono (Nat.le_succ s) (degree_bound_preserved_under_rename_polynomial _ h_norm_bound_4)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => monotone_in_degree_ball_containment_algebraic_dependence h1 (coeff_bound_variable_coefficient_bound_shift _),
      monotone_in_degree_ball_containment_algebraic_dependence h1 (coeff_bound_variable_coefficient_bound_shift _), fun o => ?_, hF', monotone_in_degree_ball_containment_algebraic_dependence h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', poly_mv_height_mono h1 monic_X_2⟩
      | some j => exact ⟨poly_mv_height_mono h1 (monic_X_sub_var _), poly_mv_height_mono h1 (monic_C_var _)⟩
    · simpa using height_C_polynomial_l1_norm_height (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [variable_inclusion_map_variable_rename_integral_element]
  h_lead_pos := Nat.one_pos
  h_eqn_monic o := by
    cases o with
    | none => exact h_measurable_2.map _
    | some j => exact Polynomial.monic_X_sub_C _
  eval_in_ideal_2 o := by
    rw [kernel_eval_hom, RingHom.mem_ker]
    erw [aeval_eval2_commute_variable_rename_integral_element]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [eval2_rename_to_fin_compat]
      exact (hF F).mpr dvd_rfl
    | some j => simp [enumerate_variables]
  minimal_monic := h_measurable_2.map _
  poly_height_bound q := by
    rw [kernel_eval_hom, RingHom.mem_ker]
    erw [aeval_eval2_commute_variable_rename_integral_element]
    simp only [aeval_X, Option.elim]
    exact eval2_divisibility_transfer hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [variable_inclusion_map_variable_rename_integral_element]

end Model


section Model
variable {E : alg_indep_data_algebraic_independence_bounding} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (h_measurable_2 : F.Monic)
  (h_norm_bound_4 : bounded_univariate_poly_of_mv s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem extend_data_base_eq : (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).eval_basis = enumerate_variables E := by
  funext k; simp [cone_data_transcendence_cone_existence.eval_basis, extend_minimal_data, variable_inclusion_map_variable_rename_integral_element, enumerate_variables] <;> rfl

theorem extend_data_point_eq : (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).eval_prim = Y := by
  simp [cone_data_transcendence_cone_existence.eval_prim, extend_minimal_data]

theorem extend_data_denom_eq :
    (extend_minimal_data s F Y hτ h_measurable_2 h_norm_bound_4 hF).field_sum_sq_bound = rename_to_fin E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (rename_to_fin E)).resultant (F.map (rename_to_fin E)).derivative (F.map (rename_to_fin E)).natDegree
    ((F.map (rename_to_fin E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, h_measurable_2.natDegree_map, Polynomial.resultant_map_map]

end Model

section integral_point_ratio_condition
variable {E : alg_indep_data_algebraic_independence_bounding} {ι : Type} {w : ι → E.K} {g : ℕ} (M : cone_data_transcendence_cone_existence g w)

attribute [local instance] cone_data_transcendence_cone_existence.alg_gen_w cone_data_transcendence_cone_existence.alg_fraction_ring_gen_w

theorem integral_element_representation_variable_rename_integral_element (z : gen w) (hz : IsIntegral (adjoin_range_bounded_integral_presentation M.eval_basis) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.eval_basis (map (algebraMap ℤ ℚ) M.field_sum_sq_bound) * z = ∑ j, aeval M.eval_basis (c j) * M.eval_prim ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.field_sum_sq_bound • z ∈ Subalgebra.toSubmodule M.order :=
    M.integral_element_times_resultant_in_order (M.isIntegral_of_coe hz)
  rw [M.order_to_submodule_eq_span_basis] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.power_basis_dim_eq_minimal_degree
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.algebraMap_gen_coe_eq_aeval,
    PowerBasis.coe_basis, M.power_basis_gen_eq_resultant_integral_basis, IntermediateField.coe_pow, M.gen_eval_prim_coe_eq] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end integral_point_ratio_condition

section section_scope_9
variable {σ : Type}

theorem aeval_in_gen_bounded_integral_presentation {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem aeval_scale_natural {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem height_sum_polynomial {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, bounded_height_number_field_conditions g (D j))
    (hm : m ≤ g) : bounded_univariate_poly_of_mv g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact coeff_bound_zero_coefficient_bound_shift g

theorem height_scale_roots_bound {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : bounded_univariate_poly_of_mv g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : bounded_univariate_poly_of_mv (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact coeff_bound_mul_coefficient_bound_shift (hW.2 k) (height_C_polynomial_l1_norm_height _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end section_scope_9

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.integral_closure_bound.integral_closure_bound_exists
