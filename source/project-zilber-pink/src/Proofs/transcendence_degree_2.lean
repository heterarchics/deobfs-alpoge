import Mathlib
import Proofs.roth_type_s_unit_equation
import Proofs.annihilator_submodule_monomials
import Proofs.alg_indep_transcendence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace roth_type_height_bounds.gaussian_sum_period_domain

open ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree AlgebraicIndependent

noncomputable section

theorem algebraic_indep_span_ne_top {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ideal_geometry_conjectures.rank_in_subset C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem transcendence_degree_eq_range {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((roth_type_height_bounds.height_of_evaluation C x : ℕ) : ℕ∞) = ideal_geometry_conjectures.rank_in_subset C (Set.range x) :=
  ENat.coe_toNat (algebraic_indep_span_ne_top x)

theorem transcendence_degree_bound_via_map {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    roth_type_height_bounds.height_of_evaluation C y ≤ roth_type_height_bounds.height_of_evaluation C x := by
  have key : ideal_geometry_conjectures.rank_in_subset C (Set.range y) ≤ ideal_geometry_conjectures.rank_in_subset C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (alg_indep_matroid_comap_indep_iff (C := C) y I).1 hI.indep
    rw [alg_indep_iff_multivariate_poly_vanishing] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [alg_indep_matroid_comap_indep_iff, alg_indep_iff_multivariate_poly_vanishing]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((roth_type_height_bounds.height_of_evaluation C y : ℕ) : ℕ∞) ≤ ((roth_type_height_bounds.height_of_evaluation C x : ℕ) : ℕ∞) := by
    rw [transcendence_degree_eq_range, transcendence_degree_eq_range]; exact key
  exact_mod_cast h2

theorem exists_max_algebraically_independent_subset_transcendence_degree_fundamentals : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = roth_type_height_bounds.height_of_evaluation C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((roth_type_height_bounds.height_of_evaluation C x : ℕ) : ℕ∞) := by
      rw [transcendence_degree_eq_range]; exact h1
    exact_mod_cast h2
  · exact (alg_indep_matroid_comap_indep_iff (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_matroid_closure_iff_adjoin] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem integer_combination_in_adjoin_transcendence_degree_fundamentals {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold roth_type_height_bounds.nat_poly_bound_growth_bound_predicates roth_type_height_bounds.basis_product
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem transcendence_degree_subadditivity_transcendence_degree_fundamentals : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      roth_type_height_bounds.height_of_evaluation C (Sum.elim p y) + roth_type_height_bounds.height_of_evaluation ℚ (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y) ≤ roth_type_height_bounds.height_of_evaluation C p + roth_type_height_bounds.height_of_evaluation ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := alg_indep_result_3_transcendence_degree_addition_formula C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have norm_inv_two_complex_le_one := alg_indep_result_3_transcendence_degree_addition_formula ℚ E (Set.range y) (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y))
  rw [← hK1] at norm_inv_two_complex_le_one
  have hb2 := alg_indep_result_2_transcendence_degree_algebraic_union ℚ E (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := integer_combination_in_adjoin_transcendence_degree_fundamentals (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := alg_indep_result_4_transcendence_degree_scalar_tower_le K1 K2 E (Set.range y)
  have hfin : ((roth_type_height_bounds.height_of_evaluation C (Sum.elim p y) : ℕ) : ℕ∞) + ((roth_type_height_bounds.height_of_evaluation ℚ (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y) : ℕ) : ℕ∞) ≤
      ((roth_type_height_bounds.height_of_evaluation C p : ℕ) : ℕ∞) + ((roth_type_height_bounds.height_of_evaluation ℚ y : ℕ) : ℕ∞) := by
    rw [transcendence_degree_eq_range, transcendence_degree_eq_range, transcendence_degree_eq_range, transcendence_degree_eq_range, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, norm_inv_two_complex_le_one]
    calc ideal_geometry_conjectures.rank_in_subset C (Set.range p) + ideal_geometry_conjectures.rank_in_subset K2 (Set.range y) + ideal_geometry_conjectures.rank_in_subset ℚ (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y))
        ≤ ideal_geometry_conjectures.rank_in_subset C (Set.range p) + ideal_geometry_conjectures.rank_in_subset K1 (Set.range y) + ideal_geometry_conjectures.rank_in_subset ℚ (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y)) := by
          gcongr
      _ = ideal_geometry_conjectures.rank_in_subset C (Set.range p) + (ideal_geometry_conjectures.rank_in_subset ℚ (Set.range (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y)) + ideal_geometry_conjectures.rank_in_subset K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem lift_integer_mod_prime_power {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem rational_vanishing_from_integer {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := lift_integer_mod_prime_power G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem rank_preservation_under_polynomial_vanishing : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      roth_type_height_bounds.height_of_evaluation ℚ (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b x) = roth_type_height_bounds.height_of_evaluation ℚ (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y) ∧ roth_type_height_bounds.height_of_evaluation ℚ x = roth_type_height_bounds.height_of_evaluation ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := rational_vanishing_from_integer x y h
  let embed_single_coord : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker embed_single_coord
  haveI : I.IsPrime := RingHom.ker_isPrime embed_single_coord
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg embed_single_coord
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective embed_single_coord
  let successor_x : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have h_succ_quotient : ∀ q : MvPolynomial ι ℚ, successor_x (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have h_aeval_eq_5 : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective successor_x := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [h_succ_quotient] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let eval_prob_indep : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let lift_alg_hom : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, eval_prob_indep (t i) = x i := by
    intro i
    simp only [eval_prob_indep, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_aeval_eq_5 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have h_bound_97 : ∀ i, lift_alg_hom (t i) = y i := by
    intro i
    simp only [lift_alg_hom, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_succ_quotient (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      ideal_geometry_conjectures.rank_in_subset ℚ (Set.range fun l => eval_prob_indep (u l)) = ideal_geometry_conjectures.rank_in_subset ℚ (Set.range fun l => lift_alg_hom (u l)) := by
    intro ν u
    have hr := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_5_transcendence_degree_aeval_invariance ℚ E E' ν (fun l => eval_prob_indep (u l)) (fun l => lift_alg_hom (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff eval_prob_indep eval_prob_indep.toRingHom.injective, map_eq_zero_iff lift_alg_hom lift_alg_hom.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b x = fun l => eval_prob_indep (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b t l) := by
    funext l; simp only [roth_type_height_bounds.nat_poly_bound_growth_bound_predicates, roth_type_height_bounds.basis_product, map_prod, map_zpow₀, htx]
  have hpy : roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b y = fun l => lift_alg_hom (roth_type_height_bounds.nat_poly_bound_growth_bound_predicates b t l) := by
    funext l; simp only [roth_type_height_bounds.nat_poly_bound_growth_bound_predicates, roth_type_height_bounds.basis_product, map_prod, map_zpow₀, h_bound_97]
  have hx' : x = fun i => eval_prob_indep (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => lift_alg_hom (t i) := funext fun i => (h_bound_97 i).symm
  constructor
  · unfold roth_type_height_bounds.height_of_evaluation; rw [hpx, hpy, transfer]
  · unfold roth_type_height_bounds.height_of_evaluation; rw [hx', hy', transfer]

theorem weierstrass_prelim_decomposition_holds : roth_type_height_bounds.galois_sum_bound_prop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact transcendence_degree_bound_via_map x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact rank_preservation_under_polynomial_vanishing E E' ι κ x y b h
  · exact transcendence_degree_subadditivity_transcendence_degree_fundamentals
  · exact exists_max_algebraically_independent_subset_transcendence_degree_fundamentals

end

end roth_type_height_bounds.gaussian_sum_period_domain
