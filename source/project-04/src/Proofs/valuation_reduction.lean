import Mathlib
import Proofs.transcendence_valuation_cover

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section

abbrev residue_field_of_valuation_subring_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) : Type := IsLocalRing.ResidueField V

open Classical in
def reduce_coeff (V : ValuationSubring dual_algebraic_closure_Q) (a : dual_algebraic_closure_Q) : residue_field_of_valuation_subring_reduction_valuation_roth V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def reduce_polynomial {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q) : MvPolynomial ι (residue_field_of_valuation_subring_reduction_valuation_roth V) :=
  ∑ m ∈ P.support, monomial m (reduce_coeff V (P.coeff m))

def reduction_ideal (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) : Ideal (MvPolynomial S.ι (residue_field_of_valuation_subring_reduction_valuation_roth V)) :=
  Ideal.span (reduce_polynomial V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def filtration_structure_valuation_eval_degree_root_set (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (i : S.ι) : MvPolynomial S.ι (residue_field_of_valuation_subring_reduction_valuation_roth V) := reduce_polynomial V (S.F i)

structure reduction_data_reduction_valuation_roth (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (reduction_ideal S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (residue_field_of_valuation_subring_reduction_valuation_roth V) ⧸ reduction_ideal S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (residue_field_of_valuation_subring_reduction_valuation_roth V), rename Sum.inl P ∈ reduction_ideal S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (residue_field_of_valuation_subring_reduction_valuation_roth V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[residue_field_of_valuation_subring_reduction_valuation_roth V] MvPolynomial S.ι (residue_field_of_valuation_subring_reduction_valuation_roth V)).toRingHom (X (Sum.inr j)) ∈ reduction_ideal S V
  maps : ∀ P ∈ reduction_ideal S V, bind₁ (filtration_structure_valuation_eval_degree_root_set S V) P ∈ reduction_ideal S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (residue_field_of_valuation_subring_reduction_valuation_roth V) O →
    reduction_ideal S V ≤ witt_ideal (residue_field_of_valuation_subring_reduction_valuation_roth V) y →
    max 1 (value_group_of_family O fun i => aeval y (filtration_structure_valuation_eval_degree_root_set S V (.inl i))) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ S.d

def reduced_formal_scheme (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V) : geometric_setup_reduction_valuation_roth (residue_field_of_valuation_subring_reduction_valuation_roth V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := reduction_ideal S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := filtration_structure_valuation_eval_degree_root_set S V
  maps := h.maps
  pole := h.pole

theorem residue_field_is_alg_closed_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) : IsAlgClosed (residue_field_of_valuation_subring_reduction_valuation_roth V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p pm_intertwining_2 hirr => ?_)
  obtain ⟨q, h_lifts_degree, hq_bound, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) pm_intertwining_2
  have total_coeff_degree : (q.map (algebraMap V dual_algebraic_closure_Q)).degree ≠ 0 := by
    rw [hqm.degree_map, hq_bound]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ total_coeff_degree
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := dual_algebraic_closure_Q)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V dual_algebraic_closure_Q (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V dual_algebraic_closure_Q)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← h_lifts_degree, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem valuation_lt_one_comap_algebra (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap dual_algebraic_closure_Q Ω)).valuation (p : dual_algebraic_closure_Q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : dual_algebraic_closure_Q)) ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap dual_algebraic_closure_Q Ω)).valuation (p : dual_algebraic_closure_Q) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : dual_algebraic_closure_Q))⁻¹ ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : dual_algebraic_closure_Q) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap dual_algebraic_closure_Q Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem reduce_coeff_of_mem (V : ValuationSubring dual_algebraic_closure_Q) (a : V) : reduce_coeff V (a : dual_algebraic_closure_Q) = IsLocalRing.residue V a := by
  simp [reduce_coeff, a.2]

theorem lift_reduced_polynomial {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reduce_polynomial V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reduce_polynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← reduce_coeff_of_mem V ⟨P.coeff m, hP m⟩]

theorem reduce_commutes_aeval {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → dual_algebraic_closure_Q) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => reduce_coeff V (w i)) (reduce_polynomial V P) = reduce_coeff V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := lift_reduced_polynomial V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => reduce_coeff V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact reduce_coeff_of_mem V (w' i)
  have exists_lift_with_decomposition : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, exists_lift_with_decomposition, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (residue_field_of_valuation_subring_reduction_valuation_roth V) (residue_field_of_valuation_subring_reduction_valuation_roth V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : dual_algebraic_closure_Q) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, reduce_coeff_of_mem]

theorem reduced_commutes (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V) (w : S.ι → dual_algebraic_closure_Q) (hw : ∀ i, w i ∈ V) :
    (reduced_formal_scheme S V h).ack_le_add_iter (fun i => reduce_coeff V (w i)) = fun i => reduce_coeff V (S.ack_le_add_iter w i) := by
  funext j
  show aeval (fun i => reduce_coeff V (w i)) (filtration_structure_valuation_eval_degree_root_set S V j) = reduce_coeff V (aeval w (S.F j))
  exact reduce_commutes_aeval V (S.F j) (h.coef j) w hw

theorem stays_in_V (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V) (w : S.ι → dual_algebraic_closure_Q)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.ack_le_add_iter w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem iterate_in_V (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V) (x : S.ι → dual_algebraic_closure_Q) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.ack_le_add_iter^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact stays_in_V S V h _ ih i

theorem residues_of_finite_dim_field_finite (K : IntermediateField ℚ dual_algebraic_closure_Q) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring dual_algebraic_closure_Q) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : dual_algebraic_closure_Q) < 1) :
    {r : residue_field_of_valuation_subring_reduction_valuation_roth V | ∃ a : V, (a : dual_algebraic_closure_Q) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : residue_field_of_valuation_subring_reduction_valuation_roth V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (residue_field_of_valuation_subring_reduction_valuation_roth V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (residue_field_of_valuation_subring_reduction_valuation_roth V) := ZMod.algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) p
  set S0 := {r : residue_field_of_valuation_subring_reduction_valuation_roth V | ∃ a : V, (a : dual_algebraic_closure_Q) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (residue_field_of_valuation_subring_reduction_valuation_roth V), (LinearIndependent (ZMod p) fun i : t => (i : residue_field_of_valuation_subring_reduction_valuation_roth V)) →
      (t : Set (residue_field_of_valuation_subring_reduction_valuation_roth V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht height_one_spectrum_of_maximal
    have hlift : ∀ i : t, ∃ a : V, (a : dual_algebraic_closure_Q) ∈ K ∧ IsLocalRing.residue V a = i := fun i => height_one_spectrum_of_maximal i.2
    choose a haK ball_image_subset using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have h_linear_indep : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := kernel_nonzero
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro moller_character_formula; apply kernel_preservation_bounded_height_polynomials_and_eigenform_exi; rw [Finset.gcd_eq_zero_iff] at moller_character_formula; exact moller_character_formula i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : dual_algebraic_closure_Q)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : residue_field_of_valuation_subring_reduction_valuation_roth V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, ball_image_subset i, Algebra.smul_def, map_intCast]
      have cubic_diophantine_bound_for_helper_fn : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => cubic_diophantine_bound_for_helper_fn i
      rw [hgcd] at h5
      have reduction_coordinate_height_dichotomy : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast reduction_coordinate_height_dichotomy)
    have lin_indep : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 h_linear_indep
    have h7 := lin_indep.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, h_lin_indep_3, h_li, lin_indep_witness⟩ := exists_linearIndependent (ZMod p) S0
  have b_finite : b.Finite := by
    by_contra hinf
    obtain ⟨t, product_valuation_bound_relation_valuation_construction, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have transcendental_derivation : LinearIndependent (ZMod p) fun i : t => (i : residue_field_of_valuation_subring_reduction_valuation_roth V) := lin_indep_witness.comp (fun i : t => (⟨i.1, product_valuation_bound_relation_valuation_construction i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t transcendental_derivation (product_valuation_bound_relation_valuation_construction.trans h_lin_indep_3)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← h_li]; exact FiniteDimensional.span_of_finite (ZMod p) b_finite
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (residue_field_of_valuation_subring_reduction_valuation_roth V)))).subset Submodule.subset_span

theorem iterate_orbit_finite_under_valuation (S : graded_system dual_algebraic_closure_Q) (x : S.ι → dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : dual_algebraic_closure_Q) < 1) : {u : S.ι → residue_field_of_valuation_subring_reduction_valuation_roth V | ∃ n, u = fun i => reduce_coeff V (S.ack_le_add_iter^[n] x i)}.Finite := by
  classical
  set G : Set dual_algebraic_closure_Q := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have h_deg : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have h_stability : ∀ n i, S.ack_le_add_iter^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [geometric_setup_reduction_valuation_roth.ack_le_add_iter]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using h_deg i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (residues_of_finite_dim_field_finite (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : residue_field_of_valuation_subring_reduction_valuation_roth V)
    {r : residue_field_of_valuation_subring_reduction_valuation_roth V | ∃ a : V, (a : dual_algebraic_closure_Q) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [reduce_coeff]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, h_stability n i, rfl⟩
  · exact Or.inl rfl

theorem residue_eq_of_close_elements (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (O : ValuationSubring Ω) (a c : dual_algebraic_closure_Q)
    (ha : a ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω)) (hc : c ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω))
    (h : O.valuation (algebraMap dual_algebraic_closure_Q Ω a - algebraMap dual_algebraic_closure_Q Ω c) < 1) :
    reduce_coeff (O.comap (algebraMap dual_algebraic_closure_Q Ω)) a = reduce_coeff (O.comap (algebraMap dual_algebraic_closure_Q Ω)) c := by
  unfold reduce_coeff
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap dual_algebraic_closure_Q Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have complex_sign_to_zmod2 : ((u : O.comap (algebraMap dual_algebraic_closure_Q Ω)) : dual_algebraic_closure_Q) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap dual_algebraic_closure_Q Ω)) : dual_algebraic_closure_Q) * (((u⁻¹ : (O.comap (algebraMap dual_algebraic_closure_Q Ω))ˣ) :
      O.comap (algebraMap dual_algebraic_closure_Q Ω)) : dual_algebraic_closure_Q) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap dual_algebraic_closure_Q Ω (((u⁻¹ : (O.comap (algebraMap dual_algebraic_closure_Q Ω))ˣ) : O.comap (algebraMap dual_algebraic_closure_Q Ω)) : dual_algebraic_closure_Q) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap dual_algebraic_closure_Q Ω))ˣ) : O.comap (algebraMap dual_algebraic_closure_Q Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap dual_algebraic_closure_Q Ω z)) hinv
  simp only [map_mul, map_one, complex_sign_to_zmod2, map_sub] at h1
  have : O.valuation (algebraMap dual_algebraic_closure_Q Ω a - algebraMap dual_algebraic_closure_Q Ω c) *
      O.valuation (algebraMap dual_algebraic_closure_Q Ω (((u⁻¹ : (O.comap (algebraMap dual_algebraic_closure_Q Ω))ˣ) : O.comap (algebraMap dual_algebraic_closure_Q Ω)) : dual_algebraic_closure_Q))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap dual_algebraic_closure_Q Ω a - algebraMap dual_algebraic_closure_Q Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem aeval_close_implies_close (ι : Type) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι dual_algebraic_closure_Q) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (fatou_component : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap dual_algebraic_closure_Q Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap dual_algebraic_closure_Q Ω) →+* O :=
    ((algebraMap dual_algebraic_closure_Q Ω).comp (O.comap (algebraMap dual_algebraic_closure_Q Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap dual_algebraic_closure_Q Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, fatou_component i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, fatou_component i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem residue_iterate_consistent (S : graded_system dual_algebraic_closure_Q) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (O : ValuationSubring Ω)
    (h : reduction_data_reduction_valuation_roth S (O.comap (algebraMap dual_algebraic_closure_Q Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → dual_algebraic_closure_Q)
    (hy : ∀ b, S.ack_le_add_iter (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap dual_algebraic_closure_Q Ω) ∧ O.valuation (y b i - algebraMap dual_algebraic_closure_Q Ω (w b i)) < 1) (b : ℤ) :
    (fun i => reduce_coeff (O.comap (algebraMap dual_algebraic_closure_Q Ω)) (S.ack_le_add_iter (w (b + 1)) i)) =
      fun i => reduce_coeff (O.comap (algebraMap dual_algebraic_closure_Q Ω)) (w b i) := by
  funext i
  have h_key_input : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap dual_algebraic_closure_Q Ω (w c j)) + algebraMap dual_algebraic_closure_Q Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.ack_le_add_iter (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply residue_eq_of_close_elements Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap dual_algebraic_closure_Q Ω (S.ack_le_add_iter (w (b + 1)) i) =
        aeval (fun j => algebraMap dual_algebraic_closure_Q Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have eval_rename_sum_inr_eq_aeval_map : algebraMap dual_algebraic_closure_Q Ω (S.ack_le_add_iter (w (b + 1)) i) - algebraMap dual_algebraic_closure_Q Ω (w b i) =
        (aeval (fun j => algebraMap dual_algebraic_closure_Q Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap dual_algebraic_closure_Q Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply aeval_close_implies_close _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact h_key_input (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem iterate_backward_orbit_shift {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem finite_orbit_is_eventually_periodic {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := iterate_backward_orbit_shift f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := iterate_backward_orbit_shift f z h (b + n.factorial) i
    have e2 := iterate_backward_orbit_shift f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end reduction_valuation_roth
