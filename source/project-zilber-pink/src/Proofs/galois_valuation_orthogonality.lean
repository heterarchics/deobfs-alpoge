import Proofs.commutator_eigenvector_stability
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.eigenvalue_polynomial_evaluation Filter
open MvPolynomial (aeval X C)

theorem hensel_lemma_style (property_N : matrix_quadratic_form_bounds.F.structural_axioms) {ι : Type} [Fintype ι] {c : ι → ℂ} (a : ∀ i, IsIntegral ℚ (c i)) (φ : ℂ →ₗ[ℚ] ℚ) {l : ι → ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, l ⬝ᵥ (σ ∘ c) = 0) : l ⬝ᵥ (fun i => φ (c i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ i, c i ∈ f.rootSet ℂ := ⟨∏ i, minpoly ℚ (c i), fun i =>
    (Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (a i))).2 (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _))⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
  replace hf := fun i => IntermediateField.subset_adjoin ℚ _ (hf i)
  generalize IntermediateField.adjoin ℚ (f.rootSet ℂ) = K at this hf
  have := Polynomial.IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (property_N K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  obtain ⟨b, hb⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (φ ∘ₗ K.val.toLinearMap)
  rw [show (fun i => (φ (c i) : ℂ)) = ∑ τ : K ≃ₐ[ℚ] K, (τ b : ℂ) • (s τ ∘ c) from funext fun i => by
    have := congrArg (algebraMap K ℂ) (trace_eq_sum_automorphisms (K := ℚ) (b * ⟨c i, hf i⟩))
    rw [show Algebra.trace ℚ K (b * ⟨c i, hf i⟩) = φ (c i) from LinearMap.congr_fun hb ⟨c i, hf i⟩, map_sum] at this
    rw [Finset.sum_apply]
    exact ((map_ratCast _ _).symm.trans this).trans (Finset.sum_congr rfl fun τ _ => by
      rw [map_mul, map_mul]; exact congrArg _ (hs τ ⟨c i, hf i⟩).symm), dotProduct_sum]
  exact Finset.sum_eq_zero fun τ _ => by rw [dotProduct_smul, h, smul_zero]

abbrev algebraic_closure_Q_in_C := algebraicClosure ℚ ℂ
abbrev evaluate_over_D (R : Type) [CommRing R] {n : ℕ} (a : vec_2 n ℤ) : vec_2 n R := fun i => a i
theorem integral_dependence_via_adjoin {Ω τ : Type} [Finite τ] (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → τ → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) (g : MvPolynomial τ algebraic_closure_Q_in_C)
    (h : ∀ x : τ → algebraic_closure_Q_in_C, (∀ f : MvPolynomial τ algebraic_closure_Q_in_C, (∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1) → aeval x f = 0) →
      aeval x g = 0) : ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) g) < 1 := by
  have it : ∀ f : MvPolynomial τ algebraic_closure_Q_in_C, ∀ᶠ ω in 𝓛, aeval (pt ω) f ∈ O ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨N, triangular_action_conditions, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 a.2)).exists_integral_multiple
      refine (h1 _ (Int.natAbs_pos.2 triangular_action_conditions)).mono fun ω e => ?_
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O ω) (K := ℂ)).1 k.tower_top
      have v := (O ω).valuation_le_one b
      rw [show (b : ℂ) = _ from hb, zsmul_eq_mul, map_mul, show (O ω).valuation N = 1 by
        rcases Int.natAbs_eq N with q | q <;> rw [q] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, e],
        one_mul] at v
      rw [MvPolynomial.aeval_C]
      exact ((O ω).valuation_le_one_iff _).1 v
    | add p q a b => exact (a.and b).mono fun ω e => by rw [map_add]; exact add_mem e.1 e.2
    | mul_X p t a => exact a.mono fun ω e => by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem e (h2 ω t)
  let J : Ideal (MvPolynomial τ algebraic_closure_Q_in_C) :=
    { carrier := {f | ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1}
      add_mem' := fun a b => (Eventually.and a b).mono fun ω e => by
        rw [map_add]; exact Valuation.map_add_lt _ e.1 e.2
      zero_mem' := Eventually.of_forall fun ω => by rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c f a => (Eventually.and a (it c)).mono fun ω e => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((O ω).valuation_le_one_iff _).2 e.2)).trans_lt e.1 }
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨m, hm⟩ := (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := algebraic_closure_Q_in_C) J).le h
  exact Eventually.mono hm fun ω e => not_le.1 fun k => e.not_ge (by rw [map_pow, map_pow]; exact one_le_pow₀ k)

variable {D : data_bundle_almost_complex_lattice_automorphic} {w w' : sq_matrix D.n ℂ}
theorem one_2 (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (al : ∀ i j, IsIntegral ℚ (w i j)) (e : w * w' = 1) (a : parabolic_automorphism_structure D.L w)
    (f : ∀ b : vec_2 D.n ℤ, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat b) = 0) → w *ᵥ evaluate_over_D ℂ b = evaluate_over_D ℂ b)
    (k : ∀ σ : ℂ ≃+* ℂ, coefficient_sum_type D (w.map σ)) : w = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have s : unit_conjugate (Pi.single j 1 : vec_2 D.n ℝ) = Pi.single j 1 := funext fun k => by
    simp [unit_conjugate, Pi.single_apply, apply_ite ofReal]
  obtain ⟨c, hc⟩ : ∃ c, c = w *ᵥ Pi.single j 1 - Pi.single j 1 := ⟨_, rfl⟩
  have c1 : ∀ i, c i = (w - 1) i j := fun i => by simp [hc, Pi.single_apply, one_apply]
  have q_bracket_bound : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (φ ∘ c) = 0 := fun x m => funext fun i => ofReal_injective
    ((congrFun (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie x _) i).symm.trans (hensel_lemma_style property_N (fun i => by
      rw [c1, Matrix.sub_apply, one_apply]
      exact (al i j).sub (by split_ifs; exacts [isIntegral_one, isIntegral_zero])) φ fun σ => by
        have := triv (ad_intertwining_map σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr a))
          ((map_mul σ.mapMatrix w w').symm.trans (by rw [e, map_one])) (k σ) (Pi.single j 1) m
        rw [s, show _ - _ = σ ∘ c from funext fun i => by simp [hc, Pi.single_apply, apply_ite σ]] at this
        exact congrFun this i))
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (φ ∘ c)
  choose b hd using hd
  replace hd : cast_vec_int_to_rat b = (d : ℚ) • (φ ∘ c) := funext fun i => (hd i).trans (zsmul_eq_mul _ _)
  have bound_iterated : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat b) = 0 := fun x m => by
    rw [hd, show int_to_rat_coe (_ • _) = ((d : ℚ) : ℝ) • int_to_rat_coe (φ ∘ c) from funext fun i => Rat.cast_mul _ _, mulVec_smul, q_bracket_bound x m, smul_zero]
  have k_leq_R_bound : c ⬝ᵥ transpose_relation D.L ℂ *ᵥ evaluate_over_D ℂ b = 0 := by
    rw [hc, sub_dotProduct, sub_eq_zero, ← vecMul_transpose, ← dotProduct_mulVec]
    refine (congrArg (fun z => _ ⬝ᵥ wᵀ *ᵥ _ *ᵥ z) (f b bound_iterated).symm).trans ?_
    rw [mulVec_mulVec, mulVec_mulVec, a.transpose_relation e]
  have card_le_two_pow_T : (φ ∘ c) ⬝ᵥ transpose_relation D.L ℚ *ᵥ cast_vec_int_to_rat b = 0 := by
    rw [← map_zero φ, ← k_leq_R_bound, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, Function.comp_apply, ← map_smul, Rat.smul_def, mul_comm]
    simp [transpose_relation, cast_vec_int_to_rat, mulVec, dotProduct]
  rw [hd, mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))] at card_le_two_pow_T
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  rw [← c1]
  refine Rat.cast_eq_zero.1 (congrFun (by_contra fun z => (quadratic_form_negativity y0_in_domain_X (w := int_to_rat_coe (φ ∘ c)) z).ne ?_) i)
  rw [q_bracket_bound _ y0_in_domain_X, mulVec_zero, smul_zero, add_zero]
  simpa [int_to_rat_coe, transpose_relation, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) card_le_two_pow_T

section
variable {n : ℕ}
abbrev separating_model_data (n : ℕ) := Bool × Fin n × Fin n
def slice_by_bool {R : Type} (x : separating_model_data n → R) (b : Bool) : sq_matrix n R := of fun i j => x (b, i, j)
def matrix_mv_polynomial_entries (n : ℕ) : Subring ((separating_model_data n → ℂ) → sq_matrix n ℂ) :=
  (Pi.ringHom fun x => (aeval x : MvPolynomial (separating_model_data n) algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] ℂ).toRingHom.mapMatrix).range
theorem bool_slice_in_polynomial_subring (b : Bool) : (slice_by_bool · b) ∈ matrix_mv_polynomial_entries n := ⟨slice_by_bool X b, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _⟩
theorem constant_matrix_in_polynomial_subring {M : sq_matrix n ℂ} (h : ∀ i j, M i j ∈ algebraic_closure_Q_in_C) : (fun _ => M) ∈ matrix_mv_polynomial_entries n :=
  ⟨of fun i j => C ⟨_, h i j⟩, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_C _ _⟩
theorem pm_adjoint_action_vanishes (L : structure_alt_jac n) {F : (separating_model_data n → ℂ) → sq_matrix n ℂ} (h : F ∈ matrix_mv_polynomial_entries n) (a : vec_2 n ℤ) :
    (fun x => ad L ℂ (F x *ᵥ evaluate_over_D ℂ a)) ∈ matrix_mv_polynomial_entries n := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨ad L _ (p *ᵥ evaluate_over_D _ a), funext fun x => (matrix_eigenspace_communication.map_ad_map _ _).trans (congrArg _ (funext fun i =>
    (RingHom.map_mulVec _ p _ i).trans (congrFun (congrArg _ (funext fun j => map_intCast _ _)) i)))⟩
theorem valuation_limit_zero_for_matrix_polynomials {Ω : Type} (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → separating_model_data n → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) {G} (g : G ∈ matrix_mv_polynomial_entries n)
    (h : ∀ x, (∀ t, IsIntegral ℚ (x t)) → (∀ F ∈ matrix_mv_polynomial_entries n, (∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (F (pt ω) i j) < 1) → F x = 0) →
      G x = 0) : ∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (G (pt ω) i j) < 1 := by
  obtain ⟨g, rfl⟩ := g
  refine eventually_all.2 fun i => eventually_all.2 fun j => integral_dependence_via_adjoin 𝓛 O pt h1 h2 (g i j) fun x hx => ?_
  have e := MvPolynomial.aeval_algebraMap_apply (R := algebraic_closure_Q_in_C) ℂ x
  refine (map_eq_zero (algebraMap algebraic_closure_Q_in_C ℂ)).1 ((e _).symm.trans (congrFun (congrFun (h _ (fun t => (x t).2) ?_) i) j))
  rintro _ ⟨p, rfl⟩ k
  exact Matrix.ext fun i j => (e (p i j)).trans ((congrArg _ (hx _ (k.mono fun ω c => c i j))).trans (map_zero _))
end
theorem galois_conjugate_preserves_algebraic_matrix {y : vec_2 D.n ℝ} (al : ∀ i j, IsAlgebraic ℚ (D.filter_add_step y i j)) {δ : gl_int D.n} (g : preserves_structure D.L D.y₀ δ) (σ : ℂ ≃+* ℂ) (i j) :
    (D.filter_add_step (multiplicative_action_instance δ y)).map σ i j ∈ algebraic_closure_Q_in_C := by
  refine IsIntegral.map σ.toRingHom.toRatAlgHom (?_ : D.filter_add_step (multiplicative_action_instance δ y) i j ∈ algebraic_closure_Q_in_C)
  rw [via_exponential, show unit_conjugate (multiplicative_action_instance δ y) = gl_int_to_matrix_R ℂ δ *ᵥ unit_conjugate y from (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg (· *ᵥ _)
    (Matrix.ext fun i j => ofReal_intCast _)), parabolic_automorphism_structure.adjoin_matrix (ad_int_equivariance g) (gl_int_to_matrix_R_inv _).1, conjugation_equivariance_simultaneous_diagonalization_lie_3 (gl_int_to_matrix_R_inv _).2, ← via_exponential]
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (intCast_mem _ _) (mem_algebraicClosure_iff.2 (al l k)))
    (intCast_mem _ _)
theorem sigma_mem_BX_iff_conditions {n : ℕ} (O : ValuationSubring ℂ) (w : sq_matrix n ℤ) (h : O.valuation (w.det : ℂ) = 1) : ∃ x : separating_model_data n → ℂ,
    (∀ t, x t ∈ O) ∧ slice_by_bool x true = (Int.castRingHom ℂ).mapMatrix w ∧ slice_by_bool x true * slice_by_bool x false = 1 :=
  ⟨fun t => cond t.1 (w t.2.1 t.2.2) ((w.det : ℂ)⁻¹ * w.adjugate t.2.1 t.2.2), fun ⟨b, i, j⟩ => by
    cases b
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])) (intCast_mem _ _)
    · exact intCast_mem _ _, rfl, by
    show (Int.castRingHom ℂ).mapMatrix w * ((w.det : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix w.adjugate) = 1
    rw [mul_smul_comm, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀
      fun z => zero_ne_one ((map_zero _).symm.trans ((congrArg _ z.symm).trans h))]⟩
theorem filter_characterization_via_valuation {Ω ι : Type} (O : Ω → ValuationSubring ℂ) (P : ι → Ω → Prop) : ∃ 𝓛 : Filter Ω, ∀ A : Ω → Prop, (∀ᶠ ω in 𝓛, A ω) ↔
    ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → A ω := by
  classical
  exact ⟨{
    sets := {A | ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → ω ∈ A}
    univ_sets := ⟨1, ∅, one_pos, fun _ _ _ => trivial⟩
    sets_of_superset := fun ⟨N, Δ, p, h⟩ s => ⟨N, Δ, p, fun ω a b => s (h ω a b)⟩
    inter_sets := fun ⟨N, Δ, p, h⟩ ⟨N', Δ', p', h'⟩ => ⟨N * N', Δ ∪ Δ', mul_pos p p', fun ω a b => by
      have l : ∀ N : ℕ, (O ω).valuation N ≤ 1 := fun N => ((O ω).valuation_le_one_iff _).2 (natCast_mem _ N)
      rw [Nat.cast_mul, map_mul] at a
      exact ⟨h ω (eq_one_of_one_le_mul_left (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_left _ c),
        h' ω (eq_one_of_one_le_mul_right (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_right _ c)⟩⟩ },
    fun _ => Iff.rfl⟩

theorem index_type_constructor (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (lv : F.theta_abelian_variety_heights) (bs : divisibility_base_property) : main_implication_chain_two_group_action_analytic_solution := by
  intro _ _ ch approx_of_leq_R frobenius_lift_degree_bound_result D y m al
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ : D.tag_of 3 => (((lv D 3).1 _).1 δ.2).1
  let Ω := {p : ValuationSubring ℂ × sq_matrix D.n ℤ // p.1.valuation (p.2.det : ℂ) = 1 ∧
    (∀ a i j, p.1.valuation ((p.2 * ad D.L ℤ a - ad D.L ℤ (p.2 *ᵥ a) * p.2) i j : ℂ) < 1) ∧
    ∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, p.1.valuation ((p.2 *ᵥ a - a) i : ℂ) < 1}
  obtain ⟨𝓛, hL⟩ := filter_characterization_via_valuation (Ω := Ω) (·.1.1) fun (δ : D.tag_of 3) ω => ∀ (σ : ℂ ≃+* ℂ) i j, ω.1.1.valuation
    (((1 - (D.filter_add_step (multiplicative_action_instance δ.1 y)).map σ) * ω.1.2.map (Int.cast : ℤ → ℂ) * (D.filter_add_step (multiplicative_action_instance δ.1 y)).map σ : sq_matrix D.n ℂ) i j) < 1
  choose pt p0 p1 p2 using fun ω : Ω => sigma_mem_BX_iff_conditions ω.1.1 ω.1.2 ω.2.1
  have mv : ∀ (W : sq_matrix D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ evaluate_over_D ℂ a = evaluate_over_D ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (evaluate_over_D ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (matrix_eigenspace_communication.map_ad_map (Int.castRingHom ℂ) a).symm
  have bounded_integrality_implies_subring : ∀ W : sq_matrix D.n ℤ, (fun _ => (Int.castRingHom ℂ).mapMatrix W) ∈ matrix_mv_polynomial_entries D.n := fun W =>
    constant_matrix_in_polynomial_subring fun i j => intCast_mem _ (W i j)
  refine ((hL _).1 (valuation_limit_zero_for_matrix_polynomials 𝓛 (·.1.1) pt (fun N p => (hL _).2 ⟨N, ∅, p, fun _ a _ => a⟩) p0
    (sub_mem (bool_slice_in_polynomial_subring true) (one_mem _)) fun x x1 us => sub_eq_zero.2 (one_2 property_N (w := slice_by_bool x true) (w' := slice_by_bool x false)
      (fun i j => x1 _) (sub_eq_zero.1 (us _ (sub_mem (mul_mem (bool_slice_in_polynomial_subring true) (bool_slice_in_polynomial_subring false)) (one_mem _))
        (.of_forall fun ω i j => ?_))) (fun z => ?_) (fun a c => funext fun i => ?_) fun σ =>
          polynomial_vanishing_implies_condition ch approx_of_leq_R (S := Set.range fun δ : D.tag_of 3 => multiplicative_action_instance δ.1 y) (Set.range_subset_iff.2 fun δ => (g δ).2.le ⟨y, m, rfl⟩)
            (fun P k => (frobenius_lift_degree_bound_result D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
            (Set.forall_mem_range.2 fun δ => ?_)))).imp fun N => Exists.imp fun Δ => And.imp_right
              fun h O w a c1 c2 abs_le_one_cases k i j => ?_
  rotate_right
  · have := h ⟨(O, w), c1, c2, abs_le_one_cases⟩ a k i j
    simp only [Pi.sub_apply, Pi.one_apply, p1] at this
    rwa [← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have double_submodule_via_product : ∀ a, slice_by_bool x true * ad D.L ℂ (evaluate_over_D ℂ a) = ad D.L ℂ (slice_by_bool x true *ᵥ evaluate_over_D ℂ a) * slice_by_bool x true := fun a => by
      rw [az]
      refine sub_eq_zero.1 (us _ (sub_mem (mul_mem (bool_slice_in_polynomial_subring true) (bounded_integrality_implies_subring _)) (mul_mem (pm_adjoint_action_vanishes D.L (bool_slice_in_polynomial_subring true) a) (bool_slice_in_polynomial_subring true)))
        (.of_forall fun ω i j => ?_))
      simp only [Pi.sub_apply, Pi.mul_apply, p1, mv, az]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ω.2.2.1 a i j
    have s : ∀ i, (Pi.single i 1 : vec_2 D.n ℂ) = evaluate_over_D ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [evaluate_over_D, Pi.single_apply]; split_ifs <;> simp
    rw [pi_eq_sum_univ' z]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    simp only [s, double_submodule_via_product]
  · refine sub_eq_zero.1 (congrFun (congrFun (us _ (sub_mem (mul_mem (bool_slice_in_polynomial_subring true) (bounded_integrality_implies_subring (of fun i _ => a i)))
      (bounded_integrality_implies_subring (of fun i _ => a i))) (.of_forall fun ω i j => ?_)) i) i)
    simp only [Pi.sub_apply, Pi.mul_apply, p1]
    rw [← map_mul, ← map_sub]
    exact ω.2.2.2 a c i
  · have q := constant_matrix_in_polynomial_subring (galois_conjugate_preserves_algebraic_matrix al (g δ) σ.symm)
    have := congrArg σ.mapMatrix (us _ (mul_mem (mul_mem (sub_mem (one_mem _) q) (bool_slice_in_polynomial_subring true)) q)
      ((hL _).2 ⟨1, {δ}, one_pos, fun ω _ k i j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p1]
        exact k δ (Finset.mem_singleton_self δ) σ.symm i j⟩))
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.filter_add_step (multiplicative_action_instance δ.1 y)).map σ.symm) = D.filter_add_step (multiplicative_action_instance δ.1 y) from σ.mapMatrix.apply_symm_apply _] at this

end almost_complex_lattice_automorphic.H.galois_valuation_matrix_polynomial
