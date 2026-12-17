import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_derivations_basis

theorem automorphism_commutes_aeval {σ A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : g (aeval x P) = aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem system_solution_ring_hom_reflect (Q : System) {A B : Type} [Field A] [Field B] (g : A →+* B)
    (x : Fin Q.N → A) (h : Q.is_cone_point (g ∘ x)) : Q.is_cone_point x := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ?_, l, fun h0 => h2 ?_⟩
  · have h3 := h1 i
    rw [← automorphism_commutes_aeval] at h3
    exact (map_eq_zero g).mp h3
  · rw [← automorphism_commutes_aeval, h0, map_zero]

theorem sum_derivations_apply_cone_valuation_derivations {K : Type} [Field K] [CharZero K] {m : ℕ} (g : Fin m → K)
    (D : Fin m → Derivation ℚ K K) (z : K) : (∑ i, g i • D i) z = ∑ i, g i * D i z := by
  simp

theorem dual_basis_proposition {K : Type} [Field K] [CharZero K] {m : ℕ} (hDE : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    (T : Fin m → K) (hT : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T)
    (D : Fin m → Derivation ℚ K K) (c : Fin m → K) (hc : ∀ i, c i ≠ 0)
    (hD : ∀ i j, D i (T j) = if i = j then c i else 0) :
    ∃ b : Basis (Fin m) K (Derivation ℚ K K), ⇑b = D := by
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simp only [sum_derivations_apply_cone_valuation_derivations, hD, Derivation.coe_zero, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hc i)
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, (d (T i) / c i) • D i := by
      have h := hDE K ⊥ K (Fin m) T hT (d - ∑ i, (d (T i) / c i) • D i) (fun z hz => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
        exact Derivation.map_algebraMap _ q) (fun j => by
        rw [Derivation.coe_sub, Pi.sub_apply, sum_derivations_apply_cone_valuation_derivations]
        simp only [hD, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [div_mul_cancel₀ _ (hc j), sub_self])
      exact sub_eq_zero.mp h
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli homogeneous_submodule_as_span, Basis.coe_mk hli homogeneous_submodule_as_span⟩

end cone_derivations_basis

theorem cone_derivations_basis : cone_implication_basic := by
  intro h_d_mul_d_inv hDE sl_condition Q n c j k X R x hL hF hS
  obtain ⟨existence_special_eigenvector, h_splits_2, hc, ⟨p₀, h_eigenvector_prop, hx₀⟩, hτ⟩ := hS
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hW : 0 < Q.W := hL.weights.1
  obtain ⟨special_eigvec_result, h_eigenvec, special_eigenvector_exists⟩ := sl_condition Q X.K R.Ω (algebraMap X.K R.Ω) x R.u hL existence_special_eigenvector hu0
  obtain ⟨h_first, h_witness_39, -⟩ := special_eigenvector_exists h_splits_2
  obtain ⟨y, h_directed⟩ : ∃ y, Q.span_set R x = y := ⟨_, rfl⟩
  have e : Q.loc_scale R.u (algebraMap X.K R.Ω ∘ x) = y := h_directed
  rw [e] at special_eigvec_result h_eigenvec h_first h_witness_39
  rw [h_directed]
  set K : IntermediateField ℚ R.Ω := gen y with hK
  have hmem : ∀ p, y p ∈ K := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have h_pow_in_k : ∀ p, Q.pow y p ∈ K := by
    intro p
    unfold System.pow
    split_ifs
    · exact pow_mem (hmem p) _
    · exact zero_mem _
  have fin_one_const_eq : Q.pow x p₀ = 1 := by
    simp [System.pow, h_eigenvector_prop, hx₀]
  have valuation_subring_integral_2 : Q.pow y p₀ = R.u ^ Q.W := by rw [h_eigenvec p₀, fin_one_const_eq, map_one, mul_one]
  have hiff_2 : R.u ^ Q.W ∈ K := valuation_subring_integral_2 ▸ h_pow_in_k p₀
  have h_maps_maximal_ideal : ∀ q : X.K, (∃ p, Q.pow x p = q) → algebraMap X.K R.Ω q ∈ K := by
    rintro q ⟨p, rfl⟩
    have h : algebraMap X.K R.Ω (Q.pow x p) = Q.pow y p / R.u ^ Q.W := by
      rw [h_eigenvec p]
      field_simp
    rw [h]
    exact div_mem (h_pow_in_k p) hiff_2
  obtain ⟨x', hx'⟩ : ∃ x' : Fin Q.N → K, ∀ p, (x' p : R.Ω) = y p :=
    ⟨fun p => ⟨y p, hmem p⟩, fun _ => rfl⟩
  have eval_extension : (algebraMap K R.Ω ∘ x') = y := funext hx'
  obtain ⟨T, h_t_exists, hTs⟩ : ∃ T : Fin (n + 1) → K, (T 0 : R.Ω) = R.u ^ Q.W ∧
      ∀ l, (T l.succ : R.Ω) = algebraMap X.K R.Ω (X.τ l) :=
    ⟨Fin.cons ⟨_, hiff_2⟩ (fun l => ⟨_, h_maps_maximal_ideal _ (hτ l)⟩), rfl, fun _ => rfl⟩
  have hi1 : AlgebraicIndependent X.K (fun _ : Unit => R.u ^ Q.W) :=
    algebraicIndependent_unique_type_iff.mpr (R.free.pow hW)
  have norm_inv_two_i_complex_le_one := X.basis.1.sumElim_comp hi1
  let ε : Fin (n + 1) → Unit ⊕ Fin n := Fin.cons (Sum.inl ()) Sum.inr
  have hε : Function.Injective ε := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [ε]
  have h_main_13 : AlgebraicIndependent ℚ T := by
    apply AlgebraicIndependent.of_comp (IntermediateField.val K)
    have h3 := norm_inv_two_i_complex_le_one.comp ε hε
    convert h3 using 1
    funext a
    cases a using Fin.cases
    · simp [ε, h_t_exists]
    · simp [ε, hTs]
  have halg : ∀ (z : K) (q : X.K), (z : R.Ω) = algebraMap X.K R.Ω q →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z q h_witness_93
    by_contra pred_trace
    have h1 := (h_main_13.option_iff_transcendental z).mpr pred_trace
    have h2 := h1.comp (Option.map Fin.succ) (Option.map_injective (Fin.succ_injective _))
    have h3 := h2.map' (f := IntermediateField.val K) Subtype.val_injective
    have h4 : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim q X.τ) := by
      apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ X.K R.Ω)
      convert h3 using 1
      funext o
      cases o <;> simp [h_witness_93, hTs]
    exact ((X.basis.1.option_iff_transcendental q).mp h4) (X.basis.isAlgebraic.isAlgebraic q)
  have gen_is_alg : ∀ p, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) (x' p) := by
    intro p
    obtain ⟨-, hneg, -, -⟩ := hL.point X.K x existence_special_eigenvector
    by_cases hwp : 0 < Q.wt p
    · have hdvd := hL.weights.2.1 p hwp.ne'
      have hle : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) hdvd
      have hm : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      apply IsAlgebraic.of_pow hm
      have hq := h_maps_maximal_ideal (Q.pow x p) ⟨p, rfl⟩
      have hsplit : x' p ^ (Q.W / (Q.wt p).toNat) = T 0 * ⟨_, hq⟩ := by
        apply Subtype.ext
        have h := h_eigenvec p
        simp only [System.pow, hwp, ite_true] at h
        simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, hx', h_t_exists]
        rw [h]
        simp [System.pow, hwp]
      rw [hsplit]
      refine IsAlgebraic.mul ?_ (halg _ _ rfl)
      exact isAlgebraic_algebraMap (⟨T 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range T))
    · rcases hneg p (not_lt.mp hwp) with h0 | ⟨hw0, h1⟩
      · refine halg _ 0 ?_
        rw [hx', ← h_directed]
        simp [System.span_set, System.loc_scale, h0]
      · refine halg _ 1 ?_
        rw [hx', ← h_directed]
        simp [System.span_set, System.loc_scale, h1, hw0]
  have hgen : gen x' = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
  have h_alg_elements : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have hle : gen x' ≤
        (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T)) K).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact IntermediateField.isAlgebraic_adjoin_iff.mpr (gen_is_alg p)
    rw [hgen] at hle
    exact ⟨fun z => mem_algebraicClosure_iff.mp
      ((IntermediateField.mem_restrictScalars ℚ).mp (hle (IntermediateField.mem_top)))⟩
  have hT : IsTranscendenceBasis ℚ T := h_main_13.isTranscendenceBasis_iff_isAlgebraic.mpr h_alg_elements
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT
  obtain ⟨D, -, h_matrix_identity_2⟩ := h_d_mul_d_inv K ⊥ (Fin (n + 1)) T hT'
  have zero_locus_subset : ((Q.W : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have h_t0_ne_zero : T 0 ≠ 0 := by
    intro h
    apply pow_ne_zero Q.W hu0
    rw [← h_t_exists, h, ZeroMemClass.coe_zero]
  let D' : Fin (n + 1) → Derivation ℚ K K :=
    Fin.cons (((Q.W : K) * T 0) • D 0) (fun i => D i.succ)
  let sigma_embedding_s_component : Fin (n + 1) → K := Fin.cons ((Q.W : K) * T 0) (fun _ => 1)
  have h_entropy_bound_5 : ∀ i, sigma_embedding_s_component i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact mul_ne_zero zero_locus_subset h_t0_ne_zero
    · exact one_ne_zero
  have hD' : ∀ i l, D' i (T l) = if i = l then sigma_embedding_s_component i else 0 := by
    intro i l
    cases i using Fin.cases
    · simp only [D', sigma_embedding_s_component, Fin.cons_zero, Derivation.smul_apply, h_matrix_identity_2, smul_eq_mul]
      split_ifs <;> simp
    · simp only [D', sigma_embedding_s_component, Fin.cons_succ, h_matrix_identity_2]
  obtain ⟨b, hb⟩ := cone_derivations_basis.dual_basis_proposition hDE T hT' D' sigma_embedding_s_component h_entropy_bound_5 hD'
  have hrel : ∀ a (z : K), R.D a (z : R.Ω) = ((D' a z : K) : R.Ω) := by
    intro a
    have hbot : ∀ z ∈ (⊥ : IntermediateField ℚ K),
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) z = 0 := by
      intro z hz
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
      exact Derivation.map_algebraMap _ q
    have h_poly_ideal : ∀ i,
        ((R.D a).compAlgebraMap K - (Algebra.linearMap K R.Ω).compDer (D' a)) (T i) = 0 := by
      intro i
      rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero, Derivation.compAlgebraMap_apply]
      change R.D a (algebraMap K R.Ω (T i)) = algebraMap K R.Ω (D' a (T i))
      rw [hD']
      simp only [IntermediateField.algebraMap_apply]
      cases a using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero =>
          rw [h_t_exists, Derivation.leibniz_pow, R.euler.1]
          simp [sigma_embedding_s_component, h_t_exists, nsmul_eq_mul, smul_eq_mul, pow_sub_one_mul hW.ne']
        | succ l1 =>
          have kernel_nonzero : (0 : Fin (n + 1)) ≠ l1.succ := (Fin.succ_ne_zero l1).symm
          rw [hTs, R.euler.2]
          simp [kernel_nonzero]
      | succ aeval_ring_hom_transcendence_composite_result =>
        cases i using Fin.cases with
        | zero =>
          rw [h_t_exists, Derivation.leibniz_pow, (R.extend _).1]
          simp
        | succ l1 =>
          rw [hTs, (R.extend _).2, X.dual]
          by_cases hjl : aeval_ring_hom_transcendence_composite_result = l1 <;> simp [sigma_embedding_s_component, hjl]
    have h := hDE K ⊥ R.Ω (Fin (n + 1)) T hT' _ hbot h_poly_ideal
    intro z
    have h2 := congrArg (fun d : Derivation ℚ K R.Ω => d z) h
    simpa [sub_eq_zero] using h2
  have hlv : ∀ v : Fin (n + 1) → K,
      algebraMap K R.Ω (multiplicity_limsup (⇑b) v) = multiplicity_limsup R.D (fun i => (v i : R.Ω)) := by
    intro v
    unfold multiplicity_limsup
    rw [RingHom.map_det, hb]
    congr 1
    ext a i
    simp [hrel]
  have pow_map_eq : ∀ p, algebraMap K R.Ω (Q.pow x' p) = Q.pow y p := by
    intro p
    unfold System.pow
    split_ifs <;> simp [hx']
  have h_ideal_saturation : Q.is_cone_point x' :=
    cone_derivations_basis.system_solution_ring_hom_reflect Q (algebraMap K R.Ω) x' (by rw [eval_extension]; exact special_eigvec_result)
  obtain ⟨f, rational_in_zmultiples_implies_zero, valuation_lt_one_5⟩ := hF K R.Ω (n + 1) c j k x' b (Nat.succ_pos n) h_ideal_saturation hgen
    (by rw [eval_extension]; exact h_first)
    (by rw [eval_extension, h_witness_39]; exact (Set.encard_image_le _ _).trans hc)
  refine ⟨(f : R.Ω), f.2, (map_ne_zero (algebraMap K R.Ω)).mpr rational_in_zmultiples_implies_zero, fun O hO => ?_⟩
  obtain ⟨v, hunit, hineq⟩ := valuation_lt_one_5 O hO
  refine ⟨fun i => (v i : R.Ω), fun i => (v i).2, fun hG => ?_, fun a ha B hB d_pow_d_pos p => ?_⟩
  · rw [← eval_extension] at hG
    exact hunit hG
  · have h := hineq a (by rw [eval_extension]; exact ha) B hB (fun p => by rw [pow_map_eq p]; exact d_pow_d_pos p) p
    have e1 : algebraMap K R.Ω (Q.pow x' p ^ k * f) = Q.pow y p ^ k * (f : R.Ω) := by
      rw [map_mul, map_pow, pow_map_eq]
      rfl
    rw [e1, hlv, show n + 1 + 2 = n + 3 from rfl] at h
    exact h

end bounded_height_framework.height_bound_conjectures_2.Cone
