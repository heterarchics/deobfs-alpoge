module
public import Proofs.kahler_differential_integrality

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.integrality_valuation_correspondence

open IsDedekindDomain NumberField Polynomial

private theorem finSuccEquiv_eval2_commutes {R B : Type} [CommRing R] [CommRing B] {n : ℕ}
    (g : R →+* B) (s : Fin n → B) (x : B) (p : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.eval₂ (MvPolynomial.eval₂Hom g s) x (MvPolynomial.finSuccEquiv R n p) =
      MvPolynomial.eval₂ g (Fin.cons x s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i using Fin.cases <;>
      simp [hp, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

private theorem homogeneous_finSuccEquiv_degree_bound {R : Type} [CommRing R] {n d : ℕ}
    {φ : MvPolynomial (Fin (n + 1)) R} (hφ : φ.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R n φ).natDegree ≤ d ∧
      (MvPolynomial.finSuccEquiv R n φ).coeff d =
        MvPolynomial.C (MvPolynomial.eval (Fin.cons 1 0) φ) := by
  have total_coeff_degree : (MvPolynomial.finSuccEquiv R n φ).natDegree ≤ d := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree φ 0).trans hφ.totalDegree_le
  refine ⟨total_coeff_degree, ?_⟩
  have h0 := hφ.finSuccEquiv_coeff_isHomogeneous d 0 (add_zero d)
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)
  rw [hC, MvPolynomial.eval_eq_eval_mv_eval',
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le total_coeff_degree)),
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [MvPolynomial.constantCoeff_eq]
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi' := hφ.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)
    simp only [Polynomial.coeff_map, MvPolynomial.eval_zero, one_pow, mul_one,
      MvPolynomial.constantCoeff_eq]
    exact hi'.coeff_eq_zero (by simp; omega)

private theorem integral_from_homogeneous_relation {B : Type} [CommRing B] (R : Subalgebra ℤ B)
    {m d : ℕ} (Φ : MvPolynomial (Fin (m + 1)) R) (hΦ : Φ.IsHomogeneous d)
    (a : Fin m → R) (hu : IsUnit (MvPolynomial.eval (Fin.cons 1 a) Φ))
    (w₀ : B) (w' : Fin m → R)
    (hrel : MvPolynomial.eval₂ (algebraMap R B)
      (Fin.cons w₀ (fun i => ((w' i : R) : B) + ((a i : R) : B) * w₀)) Φ = 0) :
    IsIntegral R w₀ := by
  classical
  let f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
    Fin.cons (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + MvPolynomial.C (a i) * MvPolynomial.X 0)
  have hf : ∀ i, (f i).IsHomogeneous 1 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [f] using MvPolynomial.isHomogeneous_X R (0 : Fin (m + 1))
    | succ i =>
      simp only [f, Fin.cons_succ]
      exact (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hσ : (MvPolynomial.bind₁ f Φ).IsHomogeneous d := by
    simpa using hΦ.aeval f hf
  obtain ⟨total_coeff_degree, hcoeff⟩ := homogeneous_finSuccEquiv_degree_bound hσ
  have aeval_homogeneous_scaling_independence_valuation : MvPolynomial.eval (Fin.cons 1 0) (MvPolynomial.bind₁ f Φ) =
      MvPolynomial.eval (Fin.cons 1 a) Φ := by
    show MvPolynomial.eval₂Hom (RingHom.id _) (Fin.cons 1 0) (MvPolynomial.bind₁ f Φ) =
      MvPolynomial.eval₂Hom (RingHom.id _) (Fin.cons 1 a) Φ
    rw [MvPolynomial.eval₂Hom_bind₁]
    refine congrArg (fun g => MvPolynomial.eval₂Hom (RingHom.id _) g Φ) ?_
    funext i
    cases i using Fin.cases <;> simp [f]
  obtain ⟨v, ratio_le_sum_cross⟩ := hu
  set G := MvPolynomial.finSuccEquiv R m (MvPolynomial.bind₁ f Φ)
  set Q := G.map (MvPolynomial.eval w')
  have h_aeval_bound_2 : Q.natDegree ≤ d := (Polynomial.natDegree_map_le).trans total_coeff_degree
  have h_degree_result : Q.coeff d = v := by
    simp [Q, Polynomial.coeff_map, hcoeff, aeval_homogeneous_scaling_independence_valuation, ratio_le_sum_cross]
  refine ⟨Polynomial.C (↑v⁻¹ : R) * Q, ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h_aeval_bound_2
    · simp [Polynomial.coeff_C_mul, h_degree_result]
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_map]
    have hcomp : (algebraMap R B).comp (MvPolynomial.eval w') =
        MvPolynomial.eval₂Hom (algebraMap R B) (fun i => algebraMap R B (w' i)) := by
      ext <;> simp
    rw [hcomp, finSuccEquiv_eval2_commutes, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁]
    convert mul_zero _
    rw [← hrel, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [f, mul_comm]

private theorem homogeneous_eval2_scaling {R S σ : Type} [CommSemiring R] [CommSemiring S]
    [Fintype σ] (f : R →+* S) (g : σ → S) (t : S) {φ : MvPolynomial σ R} {d : ℕ}
    (hφ : φ.IsHomogeneous d) :
    MvPolynomial.eval₂ f (fun i => g i * t) φ = MvPolynomial.eval₂ f g φ * t ^ d := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ i, e i = d := by
    have := hφ (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, mul_assoc]

private theorem integral_transitivity_integrality_valuation_correspondence {S T B : Type} [CommRing S] [CommRing T] [CommRing B]
    [Algebra S B] [Algebra T B] (h : S →+* T) (hh : (algebraMap T B).comp h = algebraMap S B)
    {z : B} (hz : IsIntegral S z) : IsIntegral T z := by
  obtain ⟨p, hp, hpz⟩ := hz
  exact ⟨p.map h, hp.map h, by rw [Polynomial.eval₂_map, hh]; exact hpz⟩

private theorem integral_adjoin_transitivity {B : Type} [CommRing B] (R : Subalgebra ℤ B)
    (S : Set B) (hS : ∀ s ∈ S, IsIntegral R s) {z : B} (hz : IsIntegral (Algebra.adjoin ℤ S) z) :
    IsIntegral R z := by
  have hle : Algebra.adjoin ℤ S ≤ (integralClosure R B).restrictScalars ℤ :=
    Algebra.adjoin_le fun s hs => hS s hs
  let h : Algebra.adjoin ℤ S →+* integralClosure R B :=
    { toFun := fun x => ⟨x, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact isIntegral_trans (A := integralClosure R B) z (integral_transitivity_integrality_valuation_correspondence h (by ext; rfl) hz)

private theorem simultaneous_primitive_element {L : Type} [Field L] (V : ValuationSubring L) {σ : Type}
    (F : MvPolynomial σ L) (hF : F ≠ 0) :
    ∃ (c : L) (lam_phi_x_submodule : MvPolynomial σ V), c ≠ 0 ∧
      MvPolynomial.map (algebraMap V L) lam_phi_x_submodule = MvPolynomial.C c * F ∧ ∃ e, IsUnit (lam_phi_x_submodule.coeff e) := by
  classical
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image F.support
    (fun e => V.valuation (F.coeff e)) (MvPolynomial.support_nonempty.mpr hF)
  have hγ : F.coeff e₀ ≠ 0 := MvPolynomial.mem_support_iff.mp he₀
  have hmem : ∀ e, (F.coeff e₀)⁻¹ * F.coeff e ∈ V := by
    intro e
    by_cases he : e ∈ F.support
    · obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (hmax e he)
      rw [← ha, mul_comm (a : L), ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
      exact a.2
    · simp [MvPolynomial.notMem_support_iff.mp he]
  have hrange : MvPolynomial.C (F.coeff e₀)⁻¹ * F ∈
      Set.range (MvPolynomial.map (σ := σ) (algebraMap V L)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
    rw [MvPolynomial.coeff_C_mul]
    exact ⟨⟨_, hmem e⟩, rfl⟩
  obtain ⟨lam_phi_x_submodule, h_height_bound_34⟩ := hrange
  refine ⟨(F.coeff e₀)⁻¹, lam_phi_x_submodule, inv_ne_zero hγ, h_height_bound_34, e₀, ?_⟩
  have h1 : algebraMap V L (lam_phi_x_submodule.coeff e₀) = 1 := by
    rw [← MvPolynomial.coeff_map, h_height_bound_34, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hγ]
  have h2 : lam_phi_x_submodule.coeff e₀ = 1 := Subtype.val_injective (by simpa using h1)
  rw [h2]
  exact isUnit_one

private theorem valuation_independence_single_relation {L K : Type} [Field L] [Field K] [Algebra L K]
    (V : ValuationSubring L) [Infinite (IsLocalRing.ResidueField V)] {m d : ℕ}
    (y : Fin (m + 1) → K) (F : MvPolynomial (Fin (m + 1)) L) (hF : F ≠ 0)
    (h_f_prop : F.IsHomogeneous d) (pair_weight_measure_pos : MvPolynomial.aeval y F = 0) :
    ∃ a : Fin m → L, (∀ i, a i ∈ V) ∧
      IsIntegral (Algebra.adjoin ℤ ((fun e : L => C (algebraMap L K e)) '' (V : Set L) ∪
          Set.range (fun i => C (y i.succ - algebraMap L K (a i) * y 0) * X))) (C (y 0) * X) := by
  classical
  obtain ⟨c, lam_phi_x_submodule, hc, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, e, he⟩ := simultaneous_primitive_element V F hF
  have homogeneous_degree_2 : lam_phi_x_submodule.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.of_map (f := algebraMap V L) Subtype.val_injective ?_
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    simpa using (MvPolynomial.isHomogeneous_C _ c).mul h_f_prop
  set finite_cover_structure := MvPolynomial.map (IsLocalRing.residue V) lam_phi_x_submodule with h_cover_def
  have h_norm_bound_4 : finite_cover_structure ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin (m + 1)) (IsLocalRing.ResidueField V) => p.coeff e) h0
    simp only [h_cover_def, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr he this
  have is_homogeneous_8 : finite_cover_structure.IsHomogeneous d := homogeneous_degree_2.map _
  obtain ⟨b, hb⟩ : ∃ b : Fin (m + 1) → IsLocalRing.ResidueField V,
      MvPolynomial.eval b (finite_cover_structure * MvPolynomial.X 0) ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have := (is_homogeneous_8.mul (MvPolynomial.isHomogeneous_X _ 0)).eq_zero_of_forall_eval_eq_zero cubic_diophantine_bound_for_helper_fn
    exact mul_ne_zero h_norm_bound_4 (MvPolynomial.X_ne_zero _) this
  rw [map_mul, MvPolynomial.eval_X] at hb
  have corollary_Q : b 0 ≠ 0 := right_ne_zero_of_mul hb
  have hbF : MvPolynomial.eval b finite_cover_structure ≠ 0 := left_ne_zero_of_mul hb
  choose a ha using fun i : Fin m => IsLocalRing.residue_surjective (b i.succ * (b 0)⁻¹)
  have hres : IsLocalRing.residue V (MvPolynomial.eval (Fin.cons 1 a) lam_phi_x_submodule) =
      MvPolynomial.eval₂ (RingHom.id _) b finite_cover_structure * (b 0)⁻¹ ^ d := by
    rw [← homogeneous_eval2_scaling _ _ _ is_homogeneous_8]
    show IsLocalRing.residue V (MvPolynomial.eval₂ (RingHom.id _) (Fin.cons 1 a) lam_phi_x_submodule) = _
    rw [MvPolynomial.eval₂_comp_left, h_cover_def, MvPolynomial.eval₂_map]
    simp only [RingHom.comp_id, RingHom.id_comp]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp [corollary_Q]
    | succ i => simp [ha]
  have hu : IsUnit (MvPolynomial.eval (Fin.cons 1 a) lam_phi_x_submodule) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres]
    exact mul_ne_zero hbF (pow_ne_zero _ (inv_ne_zero corollary_Q))
  set R' := Algebra.adjoin ℤ ((fun e : L => C (algebraMap L K e)) '' (V : Set L) ∪
    Set.range (fun i => C (y i.succ - algebraMap L K (a i : L) * y 0) * X)) with hR'
  have hC : ∀ v : V, C (algebraMap L K v) ∈ R' := fun v =>
    Algebra.subset_adjoin (Or.inl ⟨v, v.2, rfl⟩)
  let ψ : V →+* R' :=
    { toFun := fun v => ⟨C (algebraMap L K v), hC v⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  let w' : Fin m → R' := fun i =>
    ⟨C (y i.succ - algebraMap L K (a i : L) * y 0) * X, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  refine ⟨fun i => (a i : L), fun i => (a i).2, ?_⟩
  refine integral_from_homogeneous_relation R' (lam_phi_x_submodule.map ψ) (homogeneous_degree_2.map ψ) (fun i => ψ (a i)) ?_
    (C (y 0) * X) w' ?_
  · have : MvPolynomial.eval (Fin.cons 1 (fun i => ψ (a i))) (lam_phi_x_submodule.map ψ) =
        ψ (MvPolynomial.eval (Fin.cons 1 a) lam_phi_x_submodule) := by
      rw [MvPolynomial.eval_map]
      show _ = ψ (MvPolynomial.eval₂ (RingHom.id _) _ lam_phi_x_submodule)
      rw [MvPolynomial.eval₂_comp_left]
      simp only [RingHom.comp_id]
      congr 1
      funext i
      cases i using Fin.cases <;> simp
    rw [this]
    exact hu.map ψ
  · rw [MvPolynomial.eval₂_map]
    have existence_special_eigenvector : (Fin.cons (C (y 0) * X) (fun i => ((w' i : R') : K[X]) +
        ((ψ (a i) : R') : K[X]) * (C (y 0) * X)) : Fin (m + 1) → K[X]) = fun j => C (y j) * X := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cons_succ, w', ψ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_sub,
          map_mul]
        ring
    rw [existence_special_eigenvector, homogeneous_eval2_scaling _ _ _ homogeneous_degree_2]
    have h1 : MvPolynomial.eval₂ ((algebraMap R' K[X]).comp ψ) (fun j => C (y j)) lam_phi_x_submodule =
        C (MvPolynomial.eval₂ ((algebraMap L K).comp (algebraMap V L)) y lam_phi_x_submodule) := by
      rw [MvPolynomial.eval₂_comp_left]
      rfl
    have h0 : MvPolynomial.eval₂ ((algebraMap L K).comp (algebraMap V L)) y lam_phi_x_submodule = 0 := by
      rw [← MvPolynomial.eval₂_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      rw [← MvPolynomial.aeval_def] at *
      rw [pair_weight_measure_pos, mul_zero]
    have h2 : MvPolynomial.eval₂ ((algebraMap R' K[X]).comp ψ) (fun j => C (y j)) lam_phi_x_submodule * X ^ d = 0 := by
      rw [h1, h0]
      simp
    exact h2

private theorem subalgebra_elements_integral_integrality_valuation_correspondence {B : Type} [CommRing B] [Algebra ℤ B]
    (R : Subalgebra ℤ B) {z : B} (hz : z ∈ R) : IsIntegral R z :=
  isIntegral_algebraMap (x := (⟨z, hz⟩ : R))

private theorem valuation_linear_independence_finite {L K : Type} [Field L] [Field K] [Algebra L K]
    (V : ValuationSubring L) [Infinite (IsLocalRing.ResidueField V)] :
    ∀ (m : ℕ) (y : Fin m → K), ∃ (k : ℕ) (b : Fin k → Fin m → L), (∀ j i, b j i ∈ V) ∧
      (∀ (d : ℕ) (F : MvPolynomial (Fin k) L), F.IsHomogeneous d →
        MvPolynomial.aeval (fun j => ∑ i, algebraMap L K (b j i) * y i) F = 0 → F = 0) ∧
      ∀ i, IsIntegral (Algebra.adjoin ℤ ((fun e : L => C (algebraMap L K e)) '' (V : Set L) ∪
          Set.range (fun j => C (∑ i', algebraMap L K (b j i') * y i') * X))) (C (y i) * X) := by
  intro m
  induction m with
  | zero =>
    intro y
    refine ⟨0, fun j => j.elim0, fun j => j.elim0, ?_, fun i => i.elim0⟩
    intro d F _ hF
    rw [MvPolynomial.eq_C_of_isEmpty F] at hF ⊢
    rw [MvPolynomial.aeval_C] at hF
    rw [(algebraMap L K).injective (hF.trans (map_zero _).symm), map_zero]
  | succ m ih =>
    intro y
    by_cases hind : ∀ (d : ℕ) (F : MvPolynomial (Fin (m + 1)) L), F.IsHomogeneous d →
        MvPolynomial.aeval y F = 0 → F = 0
    · have hsum : ∀ j : Fin (m + 1),
          ∑ i, algebraMap L K (if j = i then 1 else 0) * y i = y j := by
        intro j
        simp
      refine ⟨m + 1, fun j i => if j = i then 1 else 0, ?_, ?_, ?_⟩
      · intro j i
        show (if j = i then (1 : L) else 0) ∈ V
        split_ifs
        · exact V.one_mem
        · exact V.zero_mem
      · beta_reduce
        simpa only [hsum] using hind
      · intro i
        beta_reduce
        rw [show (fun j => C (∑ i', algebraMap L K (if j = i' then (1 : L) else 0) * y i') * X) =
          (fun j => C (y j) * X) from funext fun j => by rw [hsum]]
        exact subalgebra_elements_integral_integrality_valuation_correspondence _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    · push Not at hind
      obtain ⟨d, F, h_f_prop, pair_weight_measure_pos, hF⟩ := hind
      obtain ⟨a, vars_subset_v, h_val_relation⟩ := valuation_independence_single_relation V y F hF h_f_prop pair_weight_measure_pos
      obtain ⟨k, b', h_exists_k_b, h_witness_exists, h_remainder_5⟩ :=
        ih (fun i => y i.succ - algebraMap L K (a i) * y 0)
      let b : Fin k → Fin (m + 1) → L := fun j => Fin.cons (-(∑ i, b' j i * a i)) (b' j)
      have group_convolution_form : ∀ j, ∑ i, algebraMap L K (b j i) * y i =
          ∑ i, algebraMap L K (b' j i) * (y i.succ - algebraMap L K (a i) * y 0) := by
        intro j
        rw [Fin.sum_univ_succ]
        simp only [b, Fin.cons_zero, Fin.cons_succ, map_neg, map_sum, map_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.sum_mul, neg_mul, mul_assoc]
        ring
      refine ⟨k, b, ?_, ?_, ?_⟩
      · intro j i
        cases i using Fin.cases with
        | zero =>
          show -(∑ i, b' j i * a i) ∈ V
          exact neg_mem (sum_mem fun i _ => mul_mem (h_exists_k_b j i) (vars_subset_v i))
        | succ i =>
          show b' j i ∈ V
          exact h_exists_k_b j i
      · simpa only [group_convolution_form] using h_witness_exists
      · rw [show (fun j => C (∑ i', algebraMap L K (b j i') * y i') * X) =
          (fun j => C (∑ i', algebraMap L K (b' j i') *
            (y i'.succ - algebraMap L K (a i') * y 0)) * X) from funext fun j => by rw [group_convolution_form]]
        set R := Algebra.adjoin ℤ ((fun e : L => C (algebraMap L K e)) '' (V : Set L) ∪
          Set.range (fun j => C (∑ i', algebraMap L K (b' j i') *
            (y i'.succ - algebraMap L K (a i') * y 0)) * X)) with hR
        have h_image_in_r : ∀ v ∈ (V : Set L), C (algebraMap L K v) ∈ R := fun v ratio_le_sum_cross =>
          Algebra.subset_adjoin (Or.inl ⟨v, ratio_le_sum_cross, rfl⟩)
        have h0 : IsIntegral R (C (y 0) * X) := by
          refine integral_adjoin_transitivity R _ ?_ h_val_relation
          rintro s (⟨v, ratio_le_sum_cross, rfl⟩ | ⟨i, rfl⟩)
          · exact subalgebra_elements_integral_integrality_valuation_correspondence R (h_image_in_r v ratio_le_sum_cross)
          · exact h_remainder_5 i
        intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ i =>
          have hsplit : C (y i.succ) * X = C (y i.succ - algebraMap L K (a i) * y 0) * X +
              C (algebraMap L K (a i)) * (C (y 0) * X) := by
            simp only [map_sub, map_mul]
            ring
          rw [hsplit]
          exact (h_remainder_5 i).add
            ((subalgebra_elements_integral_integrality_valuation_correspondence R (h_image_in_r (a i) (vars_subset_v i))).mul h0)

theorem valuation_algebraic_independence_fintype {L K : Type} [Field L] [Field K] [Algebra L K]
    (V : ValuationSubring L) [Infinite (IsLocalRing.ResidueField V)] {ι : Type} [Fintype ι]
    (s : ι → K) :
    ∃ (k : ℕ) (a : Fin k → ι → L), (∀ j c, a j c ∈ V) ∧
      (∀ (d : ℕ) (F : MvPolynomial (Fin k) L), F.IsHomogeneous d →
        MvPolynomial.aeval (fun j => ∑ c, algebraMap L K (a j c) * s c) F = 0 → F = 0) ∧
      ∀ c, IsIntegral (Algebra.adjoin ℤ ((fun e : L => C (algebraMap L K e)) '' (V : Set L) ∪
          Set.range (fun j => C (∑ c', algebraMap L K (a j c') * s c') * X))) (C (s c) * X) := by
  classical
  set e := Fintype.equivFin ι
  obtain ⟨k, b, le_valuation_subring, hind, hint⟩ :=
    valuation_linear_independence_finite V (Fintype.card ι) (s ∘ e.symm)
  have hsum : ∀ j, ∑ c, algebraMap L K (b j (e c)) * s c =
      ∑ i, algebraMap L K (b j i) * (s ∘ e.symm) i := by
    intro j
    rw [← Equiv.sum_comp e (fun i => algebraMap L K (b j i) * (s ∘ e.symm) i)]
    simp
  refine ⟨k, fun j c => b j (e c), fun j c => le_valuation_subring j (e c), ?_, ?_⟩
  · beta_reduce
    simpa only [hsum] using hind
  · intro c
    beta_reduce
    rw [show (fun j => C (∑ c', algebraMap L K (b j (e c')) * s c') * X) =
      (fun j => C (∑ i, algebraMap L K (b j i) * (s ∘ e.symm) i) * X) from
        funext fun j => by rw [hsum]]
    simpa using hint (e c)

end bounded_height_framework_2.gaussian_theta_transformations.integrality_valuation_correspondence
