import Mathlib
import Proofs.bounded_monic_evaluation
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data MvPolynomial

theorem linear_independent_implies_nonsingular_matrix {K Y : Type} [Field K] : ∀ (r : ℕ) (f : Fin r → Y → K), LinearIndependent K f →
    ∃ y : Fin r → Y, (Matrix.of fun i j => f i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | r + 1, f, hf => by
    obtain ⟨y, hy⟩ := linear_independent_implies_nonsingular_matrix r (fun i => f (Fin.castSucc i)) (hf.comp _ (Fin.castSucc_injective r))
    let c : Fin (r + 1) → K := fun i => (-1) ^ (i + Fin.last r : ℕ) *
      (Matrix.of fun a b => f (i.succAbove a) (y b)).det
    have hc : c (Fin.last r) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      simpa [Fin.succAbove_last] using hy
    have hg : (∑ i, c i • f i) ≠ 0 := fun h => hc (Fintype.linearIndependent_iff.1 hf c h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    refine ⟨Fin.snoc (α := fun _ => Y) y x, ?_⟩
    rw [Matrix.det_succ_column _ (Fin.last r)]
    convert hx using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Matrix.of fun i j => f i (Fin.snoc (α := fun _ => Y) y x j)).submatrix i.succAbove
        (Fin.last r).succAbove = Matrix.of fun a b => f (i.succAbove a) (y b) := by
      ext a b; simp [Fin.succAbove_last]
    rw [hs]; simp only [Matrix.of_apply, Fin.snoc_last]; ring

theorem extract_linearly_independent_subfamily {K Y ι : Type} [Field K] [Fintype ι] (v : ι → Y → K) :
    ∃ (r : ℕ) (σ : Fin r → ι), LinearIndependent K (fun j => v (σ j)) ∧ Function.Injective σ ∧
      ∀ c, v c ∈ Submodule.span K (Set.range fun j => v (σ j)) := by
  obtain ⟨b, hb, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  have hmem : ∀ j : Fin (Fintype.card b), ∃ c, v c = ((e.symm j : b) : Y → K) := fun j => hb (e.symm j).2
  choose σ hσ using hmem
  have hvs : (fun j => v (σ j)) = fun j => ((e.symm j : b) : Y → K) := funext hσ
  have h_ring_extension : LinearIndependent K fun j => v (σ j) := by
    rw [hvs]; exact hli.comp _ e.symm.injective
  refine ⟨_, σ, h_ring_extension, fun i j h => h_ring_extension.injective (by simp only [h]), fun c => ?_⟩
  have hr : Set.range (fun j => v (σ j)) = b := by
    rw [hvs]; ext u; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  rw [hr, exists_integer_valued_element_sharing_kernel]; exact Submodule.subset_span ⟨c, rfl⟩

theorem valuation_product_lt_one_valuation_ring_properties_2 {V : ValuationSubring ℂ} {x y : ℂ} (hx : V.valuation x ≤ 1) (hy : V.valuation y < 1) :
    V.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem valuation_of_small_integer_is_one {n : ℤ} {p : ℕ} (hp : p.Prime) (h0 : n ≠ 0) (hn : |n| < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have hle : ∀ k : ℤ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (intCast_mem V k)
  refine le_antisymm (hle n) (not_lt.1 fun hlt => ?_)
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnd : ¬ p ∣ n.natAbs := fun hd => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd
      have h2 : (n.natAbs : ℤ) < p := by rw [Int.natCast_natAbs]; exact hn
      omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * n : ℤ) : ℂ) = 1 := by rw [huw]; simp
  have h2 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ (valuation_product_lt_one_valuation_ring_properties_2 (hle u) (by exact_mod_cast hV)) (valuation_product_lt_one_valuation_ring_properties_2 (hle w) hlt)
  rw [h1, Valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem integral_element_in_valuation_subring_valuation_ring_properties_2 {y : ℂ} (h : IsIntegral ℤ y) (V : ValuationSubring ℂ) : y ∈ V := by
  have h' : IsIntegral (V.valuation.integer) y := h.tower_top
  have := (Valuation.integer.integers V.valuation).mem_of_integral h'
  exact (V.valuation_le_one_iff _).1 this

theorem bounded_denominator_in_valuation_subring {R : ℕ} {z : ℂ} (hz : vanishing_ideal_cone_geometry R z) {p : ℕ} (hp : p.Prime) (h_has_fderiv_5 : R < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : z ∈ V := by
  obtain ⟨P, hP0, -, hPc, hPz⟩ := hz
  have hlc : V.valuation (P.leadingCoeff : ℂ) = 1 :=
    valuation_of_small_integer_is_one hp (Polynomial.leadingCoeff_ne_zero.2 hP0) (lt_of_le_of_lt (hPc P.natDegree) (by exact_mod_cast h_has_fderiv_5)) V hV
  have hmem : P.leadingCoeff • z ∈ V := integral_element_in_valuation_subring_valuation_ring_properties_2 (isIntegral_leadingCoeff_smul (p := P) (x := z) hPz) V
  rw [zsmul_eq_mul, ← V.valuation_le_one_iff, Valuation.map_mul, hlc, one_mul] at hmem
  exact (V.valuation_le_one_iff _).1 hmem

theorem bounded_denominator_in_algebraic_closure {R : ℕ} {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : z ∈ algebraic_closure_Q_in_C := by
  obtain ⟨P, hP0, -, -, hPz⟩ := h
  have : IsAlgebraic ℤ z := ⟨P, hP0, hPz⟩
  exact (this.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

section
variable {T : structure_equiv_lift}

theorem evaluation_determines_function (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 := T.ind {f} ((linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf)
  exact (linearIndepOn_singleton_iff ℂ).1 h1 (funext fun x => h x)

theorem eval_commutes_with_aeval_valuation_ring_properties_2 {κ : Type} (z : κ → T.R) (x : T.X) (P : MvPolynomial κ algebraic_closure_Q_in_C) :
    T.ev x (aeval z P) = aeval (fun i => T.ev x (z i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem homogeneous_aeval_scaling_valuation_ring_properties_2 {κ : Type} {Q : MvPolynomial κ algebraic_closure_Q_in_C} {j : ℕ} (hQ : Q.IsHomogeneous j) (c : ℂ) (w : κ → ℂ) :
    aeval (c • w) Q = c ^ j * aeval w Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : m.degree = j := by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, total_coeff_degree]; ring

theorem valuation_of_aeval_homogeneous {κ : Type} (z : κ → T.R) (hz : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (z i)) {Q : MvPolynomial κ algebraic_closure_Q_in_C} {j : ℕ}
    (hQ : Q.IsHomogeneous j) : T.cyclic_vector_property_cartan_subalgebra_spectral j (aeval z Q) := by
  intro s x
  show T.ev (s • x) (aeval z Q) = s.1 ^ j * T.ev x (aeval z Q)
  rw [eval_commutes_with_aeval_valuation_ring_properties_2, eval_commutes_with_aeval_valuation_ring_properties_2]
  have : (fun i => T.ev (s • x) (z i)) = s.1 • fun i => T.ev x (z i) := by
    funext i; simpa [Pi.smul_apply] using hz i s x
  rw [this, homogeneous_aeval_scaling_valuation_ring_properties_2 hQ]

theorem valuation_determines_homogeneous_component {κ : Type} (z : κ → T.R) (hz : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (z i)) (d : ℕ) (P : MvPolynomial κ algebraic_closure_Q_in_C)
    (h : T.cyclic_vector_property_cartan_subalgebra_spectral d (aeval z P)) : aeval z P = aeval z (homogeneousComponent d P) := by
  classical
  set N := max P.totalDegree d + 1 with hN
  have hP : P = ∑ j ∈ Finset.range N, homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj hj'
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← sub_eq_zero]
  refine evaluation_determines_function _ fun x => ?_
  have hsum : ∀ y, T.ev y (aeval z P) =
      ∑ j ∈ Finset.range N, T.ev y (aeval z (homogeneousComponent j P)) := by
    intro y; conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ j (s : ℂˣ), T.ev (s • x) (aeval z (homogeneousComponent j P)) =
      s.1 ^ j * T.ev x (aeval z (homogeneousComponent j P)) :=
    fun j s => valuation_of_aeval_homogeneous z hz (homogeneousComponent_isHomogeneous j P) s x
  have key : ∀ s : ℂ, s ≠ 0 → ∑ j ∈ Finset.range N,
      T.ev x (aeval z (homogeneousComponent j P)) * (s ^ j - s ^ d) = 0 := by
    intro s hs
    have h1 : T.ev (Units.mk0 s hs • x) (aeval z P) = s ^ d * T.ev x (aeval z P) := h (Units.mk0 s hs) x
    rw [hsum, hsum] at h1
    simp only [eval2_homogeneous_scaling_compatible_embedding_lifting, Units.val_mk0] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (T.ev x (aeval z (homogeneousComponent j P))) * (Polynomial.X ^ j - Polynomial.X ^ d)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun s (hs : s ≠ 0) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact key s hs
  have hc0 : ∀ j ∈ Finset.range N, j ≠ d → T.ev x (aeval z (homogeneousComponent j P)) = 0 := by
    intro j hj h_j_def
    have h2 := congrArg (fun q => Polynomial.coeff q j) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, h_j_def, hj, mul_sub] using h2
  have hd : d ∈ Finset.range N := by simp only [Finset.mem_range, N]; omega
  rw [map_sub, hsum x, Finset.sum_eq_single d (fun j hj h_j_def => hc0 j hj h_j_def) (fun h => absurd hd h)]
  exact sub_self _

end

def finset_degree_d_monomials (κ : Type) [Fintype κ] (d : ℕ) : Finset (κ →₀ ℕ) := by
  classical exact ((Finset.univ : Finset (κ → Fin (d + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)).filter fun c => c.degree = d

theorem mem_finset_degree_d_iff_degree_eq {κ : Type} [Fintype κ] {d : ℕ} {c : κ →₀ ℕ} : c ∈ finset_degree_d_monomials κ d ↔ c.degree = d := by
  classical
  unfold finset_degree_d_monomials
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  · have : c i ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i; simp

theorem card_degree_d_monomials_bound {κ : Type} [Fintype κ] (d : ℕ) : (finset_degree_d_monomials κ d).card ≤ (d + 1) ^ Fintype.card κ := by
  classical
  unfold finset_degree_d_monomials
  refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
  simp

theorem homogeneous_component_as_monomial_sum {κ : Type} [Fintype κ] (d : ℕ) (P : MvPolynomial κ algebraic_closure_Q_in_C) :
    homogeneousComponent d P = ∑ c ∈ finset_degree_d_monomials κ d, monomial c (P.coeff c) := by
  classical
  ext c'
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : c'.degree = d
  · rw [if_pos h, if_pos (mem_finset_degree_d_iff_degree_eq.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (mem_finset_degree_d_iff_degree_eq.1 h'))]

theorem product_of_bounded_powers_is_bounded {R : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ R) (w : κ → ℂ) (hw : ∀ k, vanishing_ideal_cone_geometry R (w k))
    (c : κ →₀ ℕ) (hc : ∀ k, c k ≤ R) : vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[8] R) (c.prod fun k n => w k ^ n) := by
  have house_pow_le_pow_house : ∀ k, vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[4] R) (w k ^ c k) := by
    intro k
    have := tower_exp_and_integral_bounds.bounded_finprod (s := Finset.range (c k)) (f := fun _ => w k) (by simpa using hc k) (fun _ _ => hw k)
    simpa using this
  have := tower_exp_and_integral_bounds.bounded_finprod (s := c.support) (f := fun k => w k ^ c k) (R := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[4] R)
    ((Finset.card_le_univ _).trans (hκ.trans (tower_exp_and_integral_bounds.R_le_iterated_F 4 R))) (fun k _ => house_pow_le_pow_house k)
  simpa [Finsupp.prod, ← Function.iterate_add_apply] using this

theorem matrix_det_algebraic {R r : ℕ} (hB : growth_param_conditions R) (hr : r ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates R) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i j, vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[8] R) (M i j)) : vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[20] R) M.det := by
  have h2 : ∀ k, 2 ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[k] R := fun k => le_trans (by unfold growth_param_conditions at hB; omega) (tower_exp_and_integral_bounds.R_le_iterated_F k R)
  rw [Matrix.det_apply]
  have H_product_rule : ∀ τ : Equiv.Perm (Fin r), vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[12] R) (∏ i, M (τ i) i) := by
    intro τ
    have := tower_exp_and_integral_bounds.bounded_finprod (s := Finset.univ) (f := fun i => M (τ i) i) (R := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[8] R)
      (by simpa using hr.trans (tower_exp_and_integral_bounds.subring_monotonicity (k := 1) (l := 8) (by norm_num) R)) (fun i _ => hM _ _)
    simpa [← Function.iterate_add_apply] using this
  have log_height_bound_2 : ∀ τ : Equiv.Perm (Fin r), vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[16] R) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := by
    intro τ
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[12] R) (((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      refine tower_exp_and_integral_bounds.alpha_k_is_integer ?_ (le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12))
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
        simp only [Units.val_one, Units.val_neg, abs_neg, abs_one] <;>
        exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12)
    have := tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom hs (H_product_rule τ) (h2 12)
    simpa [← Function.iterate_add_apply] using this
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[16] R := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (tower_exp_and_integral_bounds.factorial_le_tower_exp r).trans ((tower_exp_and_integral_bounds.strict_mono_iff hr).trans (tower_exp_and_integral_bounds.subring_monotonicity (by norm_num : 2 ≤ 16) R))
  have := tower_exp_and_integral_bounds.bounded_finsum (s := Finset.univ) (R := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[16] R) (f := fun τ => Equiv.Perm.sign τ • ∏ i, M (τ i) i)
    hcard (fun τ _ => log_height_bound_2 τ)
  simpa [← Function.iterate_add_apply] using this

theorem g_implies_f_property_valuation_ring_properties_2 {F : ℕ → ℕ} (g : fast_growing_structure F) : finite_witness_existence_derivations_valuations_frobenius F := by
  classical
  intro T m R hM d hd X hX H p hp h_has_fderiv_5 V hV a hda boolean_component_weight
  obtain ⟨hB, hκ, -⟩ := hM
  have hA : ∀ k ≤ 16384, tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[k] R ≤ F R := fun k hk =>
    (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k hB hk).trans ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le)
      (by norm_num : 1 ≤ 9) R).trans (g.le R))
  have h_weights_transform : R < p := lt_of_le_of_lt (hA 0 (by norm_num) : R ≤ F R) h_has_fderiv_5
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ x ∈ X, ∀ i, vanishing_ideal_cone_geometry R (T.ev x (m.z i)) := fun x hx i => hX x hx (i, ())
  have hqb : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ algebraic_closure_Q_in_C := fun x hx i => bounded_denominator_in_algebraic_closure (implies_hecke_eigenvec_and_sl2_triple_3 x hx i)
  have h_norm_bound_2 : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ V := fun x hx i => bounded_denominator_in_valuation_subring (implies_hecke_eigenvec_and_sl2_triple_3 x hx i) hp h_weights_transform V hV
  have hadj : ∀ b : m.A V ⊤, b.1 ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := by
    intro b
    have hle : m.A V ⊤ ≤ (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, -, rfl⟩; exact Subalgebra.algebraMap_mem _ q
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle b.2
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, aeval m.z P = a.1 := by
    have := hadj a
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have h_divides_2 := valuation_determines_homogeneous_component m.z m.integer_matrix_one d P (by rw [hP]; exact hda)
  have haM : a.1 = ∑ c ∈ finset_degree_d_monomials m.κ d, algebraMap algebraic_closure_Q_in_C T.R (P.coeff c) * m.monomial_two_var c := by
    rw [← hP, h_divides_2, homogeneous_component_as_monomial_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aeval_monomial]; rfl
  have hcle : ∀ c ∈ finset_degree_d_monomials m.κ d, ∀ k, c k ≤ R := by
    intro c hc k
    have : c k ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [mem_finset_degree_d_iff_degree_eq.1 hc] at this; omega
  let theta_power_homogeneous_poly : X → m.κ → algebraic_closure_Q_in_C := fun x i => ⟨T.ev x.1 (m.z i), hqb x.1 x.2 i⟩
  let minimal_bound_implies_main : finset_degree_d_monomials m.κ d → X → algebraic_closure_Q_in_C := fun c x => c.1.prod fun i k => theta_power_homogeneous_poly x i ^ k
  have hvf : ∀ c x, algebraMap algebraic_closure_Q_in_C ℂ (minimal_bound_implies_main c x) = T.ev x.1 (m.monomial_two_var c.1) := by
    intro c x
    simp only [minimal_bound_implies_main, structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow]
    rfl
  let va : X → algebraic_closure_Q_in_C := fun x => ∑ c : finset_degree_d_monomials m.κ d, P.coeff c.1 * minimal_bound_implies_main c x
  have hva : ∀ x : X, algebraMap algebraic_closure_Q_in_C ℂ (va x) = T.ev x.1 a.1 := by
    intro x
    rw [haM, ← Finset.sum_coe_sort (finset_degree_d_monomials m.κ d) (fun c => algebraMap algebraic_closure_Q_in_C T.R (P.coeff c) * m.monomial_two_var c),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, hvf, AlgHom.commutes]
  obtain ⟨r, σ, hli, hσ, h_deformation⟩ := extract_linearly_independent_subfamily (K := algebraic_closure_Q_in_C) (Y := X) minimal_bound_implies_main
  obtain ⟨y, hy⟩ := linear_independent_implies_nonsingular_matrix r (fun j => minimal_bound_implies_main (σ j)) hli
  have hmem : va ∈ Submodule.span algebraic_closure_Q_in_C (Set.range fun j => minimal_bound_implies_main (σ j)) := by
    have : va = ∑ c : finset_degree_d_monomials m.κ d, P.coeff c.1 • minimal_bound_implies_main c := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, va]
    rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (h_deformation c)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_in_C).1 hmem
  have complex_sign_to_zmod2 : ∀ x, va x = ∑ i, μ i * minimal_bound_implies_main (σ i) x := fun x => by
    rw [← hμ]; simp [Finset.sum_apply]
  set f : T.R := a.1 - ∑ i, algebraMap algebraic_closure_Q_in_C T.R (μ i) * m.monomial_two_var (σ i).1 with hf
  have h_monomial_in_adjoin : ∀ c, m.monomial_two_var c ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := by
    intro c; unfold structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var Finsupp.prod
    exact Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _
  have boundary_prop : ∀ c ∈ finset_degree_d_monomials m.κ d, T.cyclic_vector_property_cartan_subalgebra_spectral d (m.monomial_two_var c) := by
    intro c hc
    have := valuation_of_aeval_homogeneous m.z m.integer_matrix_one (isHomogeneous_monomial (1 : algebraic_closure_Q_in_C) (mem_finset_degree_d_iff_degree_eq.1 hc))
    rwa [aeval_monomial, map_one, one_mul] at this
  have hfix : f ∈ T.span_implies m.Γ := (m.full f).2 (Subalgebra.sub_mem _ (hadj a)
    (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (h_monomial_in_adjoin _)))
  have hDf : T.cyclic_vector_property_cartan_subalgebra_spectral d f := by
    intro s x
    show T.ev (s • x) f = s.1 ^ d * T.ev x f
    have ha' : T.ev (s • x) a.1 = s.1 ^ d * T.ev x a.1 := hda s x
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [ha', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T.ev (s • x) (m.monomial_two_var (σ i).1) = s.1 ^ d * T.ev x (m.monomial_two_var (σ i).1) from boundary_prop _ (σ i).2 s x]
    ring
  have h_homogeneous_in_set : ∀ x ∈ X, T.ev x f = 0 := by
    intro x hx
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [← hva ⟨x, hx⟩, complex_sign_to_zmod2 ⟨x, hx⟩, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hvf]
  set M : Matrix (Fin r) (Fin r) algebraic_closure_Q_in_C := Matrix.of fun i j => minimal_bound_implies_main (σ i) (y j) with matrix_def_proof
  have hvm : Matrix.vecMul μ M = fun j => va (y j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    rw [complex_sign_to_zmod2]
  have differentiability_of_matrix_determinant : IsUnit M.det := isUnit_iff_ne_zero.2 hy
  have h_scale_nonzero : μ = Matrix.vecMul (fun j => va (y j)) M⁻¹ := by
    rw [← hvm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, Matrix.vecMul_one]
  have norm_sum_eq_m : ∀ i j, algebraMap algebraic_closure_Q_in_C ℂ (M i j) = (σ i).1.prod fun k n => T.ev (y j).1 (m.z k) ^ n := by
    intro i j
    simp only [M, Matrix.of_apply, minimal_bound_implies_main, Finsupp.prod, map_prod, map_pow]
    rfl
  have h_diag_result_2 : ∀ i j, algebraMap algebraic_closure_Q_in_C ℂ (M i j) ∈ V := by
    intro i j
    rw [norm_sum_eq_m]
    simp only [Finsupp.prod]
    exact prod_mem fun k _ => pow_mem (h_norm_bound_2 _ (y j).2 k) _
  have hr : r ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates R := by
    have h1 : r ≤ (finset_degree_d_monomials m.κ d).card := by
      simpa using Fintype.card_le_of_injective σ hσ
    exact h1.trans ((card_degree_d_monomials_bound d).trans (tower_exp_and_integral_bounds.two_pow_q_leq_C (by omega) (by omega)))
  have vanishing_ideal_cone : vanishing_ideal_cone_geometry (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[20] R) (M.map (algebraMap algebraic_closure_Q_in_C ℂ)).det := by
    refine matrix_det_algebraic hB hr _ fun i j => ?_
    rw [Matrix.map_apply, norm_sum_eq_m]
    exact product_of_bounded_powers_is_bounded hκ _ (fun k => implies_hecke_eigenvec_and_sl2_triple_3 _ (y j).2 k) _ (hcle _ (σ i).2)
  have hδ : algebraMap algebraic_closure_Q_in_C ℂ M.det = (M.map (algebraMap algebraic_closure_Q_in_C ℂ)).det := RingHom.map_det _ _
  have h_delta_inv : (algebraMap algebraic_closure_Q_in_C ℂ M.det)⁻¹ ∈ V := by
    rw [hδ]
    exact bounded_denominator_in_valuation_subring (tower_exp_and_integral_bounds.property_preserved_under_inverse vanishing_ideal_cone) hp (lt_of_le_of_lt (hA 20 (by norm_num)) h_has_fderiv_5) V hV
  have hinv : ∀ i j, algebraMap algebraic_closure_Q_in_C ℂ (M⁻¹ i j) ∈ V := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀]
    refine mul_mem h_delta_inv ?_
    let evaluation_subspace : Matrix (Fin r) (Fin r) V.toSubring := Matrix.of fun i j => ⟨_, h_diag_result_2 i j⟩
    have h1 : (algebraMap algebraic_closure_Q_in_C ℂ).mapMatrix M = V.toSubring.subtype.mapMatrix evaluation_subspace := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (algebraMap algebraic_closure_Q_in_C ℂ) M) i) j
    rw [h1, ← RingHom.map_adjugate] at h2
    have h3 : algebraMap algebraic_closure_Q_in_C ℂ (M.adjugate i j) = (evaluation_subspace.adjugate i j : ℂ) := h2
    rw [h3]; exact (evaluation_subspace.adjugate i j).2
  have h_val_lt_one_7 : ∀ i, V.valuation (algebraMap algebraic_closure_Q_in_C ℂ (μ i)) < 1 := by
    intro i
    rw [h_scale_nonzero]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [mul_comm]
    refine valuation_product_lt_one_valuation_ring_properties_2 ((V.valuation_le_one_iff _).2 (hinv j i)) ?_
    rw [hva]; exact boolean_component_weight _ (y j).2
  have hfin : a.1 = ∑ i, algebraMap algebraic_closure_Q_in_C T.R (μ i) * m.monomial_two_var (σ i).1 := sub_eq_zero.1 (H f hfix hDf h_homogeneous_in_set)
  have h_monic_6 : ∀ c, m.monomial_two_var c ∈ m.A V ⊤ := by
    intro c; unfold structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var Finsupp.prod
    exact Subring.prod_mem _ fun k _ =>
      Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self k))) _
  have hermitian_matrix_eq : ∀ i, algebraMap algebraic_closure_Q_in_C T.R (μ i) ∈ m.A V ⊤ := fun i =>
    Subring.subset_closure (Or.inl ⟨μ i, ⟨(V.valuation_le_one_iff _).1 (h_val_lt_one_7 i).le, by simp⟩, rfl⟩)
  have hsum : a = ∑ i, (⟨_, hermitian_matrix_eq i⟩ : m.A V ⊤) * ⟨_, h_monic_6 (σ i).1⟩ := by
    apply Subtype.ext; rw [hfin]; push_cast; rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨μ i, h_val_lt_one_7 i, rfl⟩)

theorem g_implies_transformed_f_property {F : ℕ → ℕ} (g : fast_growing_structure F) : finite_witness_existence_derivations_valuations_frobenius (iterate_99 F) := by
  intro T m R hM d hd X hX H p hp h_has_fderiv_5
  have fiber_product_construction : id ≤ F := fun n =>
    (Function.id_le_iterate_of_id_le (fun k => (lt_ack_right 6 k).le) 9 n).trans (g.le n)
  exact g_implies_f_property_valuation_ring_properties_2 g T m R hM d hd X hX H p hp
    (lt_of_le_of_lt (Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 1 ≤ 99) R : F R ≤ iterate_99 F R) h_has_fderiv_5)

end fast_growing_bounds_algebraic.M.main_hypotheses_bundle_automorphic_transfer_framework_2
