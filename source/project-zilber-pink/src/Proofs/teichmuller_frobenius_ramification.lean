import Mathlib
import Proofs.derivation_teichmuller

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded

open IsLocalRing in
theorem mem_maximal_ideal_iff_norm_lt_one_teichmuller_lifting_and_ramification {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (a : V) : a ∈ maximalIdeal V ↔ ‖j a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have ha : ‖j a‖ ≤ 1 := (hV a).1 a.2
  constructor
  · intro hu
    by_contra hlt
    have h1 : ‖j a‖ = 1 := le_antisymm ha (not_lt.1 hlt)
    have ha0 : (a : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hb : (a : ℂ)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    exact hu (IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext (by simp [ha0])))
  · rintro hlt ⟨u, hu⟩
    have hb : ‖j ((u⁻¹ : Vˣ) : V)‖ ≤ 1 := (hV _).1 (u⁻¹ : Vˣ).1.2
    have hm : ((u : V) : ℂ) * ((u⁻¹ : Vˣ) : V) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have := congrArg (fun t => ‖j t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    rw [hu] at this
    have h0 : 0 ≤ ‖j ((u⁻¹ : Vˣ) : V)‖ := norm_nonneg _
    nlinarith [norm_nonneg (j (a : ℂ))]

open IsLocalRing Polynomial in
theorem residue_element_algebraic_over_prime_field {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have h_w_ne_zero : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with hf_def
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have integrality_under_hasse_derivative_property : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have h_deg : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [integrality_under_hasse_derivative_property] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have h_ne_zero_14 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have h_w_prime_in_v : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', h_w_prime_in_v⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one_teichmuller_lifting_and_ramification j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have c_in_span : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [h_ne_zero_14]; exact h_deg n)
  have bounded_integral_power_and_root : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have h_poly_eval_zero_4 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), c_in_span i⟩ : V) * ⟨w', h_w_prime_in_v⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using bounded_integral_power_and_root
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), c_in_span n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, h_deg n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one_teichmuller_lifting_and_ramification j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, h_ne_zero_14]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) h_poly_eval_zero_4
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), c_in_span _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem residue_field_frobenius_fixed_point {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one_teichmuller_lifting_and_ramification j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, block_sign_matrix⟩ := residue_element_algebraic_over_prime_field j V hV z
  have total_coeff_degree : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add total_coeff_degree, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← block_sign_matrix]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
  set y := residue V z
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {y}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {y}) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := IntermediateField.adjoin (ZMod p) {y})
  rw [ZMod.card] at hcard
  refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {y}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self (ZMod p) y⟩ :
    IntermediateField.adjoin (ZMod p) {y})
  rw [hcard] at h1
  exact congrArg Subtype.val h1


open IsLocalRing in
theorem residue_field_char_p_teichmuller_lifting_and_ramification {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one_teichmuller_lifting_and_ramification j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem fixed_point_of_frobenius_is_natural {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra kernel_nonzero
  simp only [not_exists] at kernel_nonzero
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have total_coeff_degree : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have h1 := (CharP.natCast_eq_natCast K p).1 hab
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  have hS : insert c ((Finset.range p).image (fun n : ℕ => (n : K))) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      have := map_natCast (frobenius K p) n
      rwa [frobenius_def] at this
  have hcard : (insert c ((Finset.range p).image (fun n : ℕ => (n : K)))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
    exact kernel_nonzero n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem frobenius_iterate_power_teichmuller_lifting_and_ramification {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem uniform_frobenius_exponent_for_finset {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact frobenius_iterate_power_teichmuller_lifting_and_ramification x ha e
  · exact frobenius_iterate_power_teichmuller_lifting_and_ramification x (hs x hx') f

def iterate_ring_hom {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (iterate_ring_hom f n)

theorem iterate_ring_hom_add {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (iterate_ring_hom f a).comp (iterate_ring_hom f b) = iterate_ring_hom f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (iterate_ring_hom f a)).comp (iterate_ring_hom f b) = f.comp (iterate_ring_hom f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem iterate_ring_hom_commutes {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (iterate_ring_hom f n) = (iterate_ring_hom f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (iterate_ring_hom f n)) = (f'.comp (iterate_ring_hom f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem frobenius_iterate_eq_pow {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    iterate_ring_hom (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [iterate_ring_hom]
  | succ n ih =>
    show frobenius K p (iterate_ring_hom (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def norm_polynomial_product {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (iterate_ring_hom f i) h

theorem norm_polynomial_product_decompose {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    norm_polynomial_product f h (a + b) = norm_polynomial_product f h a * MvPolynomial.map (iterate_ring_hom f a) (norm_polynomial_product f h b) := by
  unfold norm_polynomial_product
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, iterate_ring_hom_add]

theorem norm_polynomial_one_eq_self {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    norm_polynomial_product f h 1 = h := by
  unfold norm_polynomial_product
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem norm_polynomial_homogeneous_degree {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (norm_polynomial_product f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (iterate_ring_hom f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [norm_polynomial_product] using this

theorem norm_polynomial_map_commutes {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (norm_polynomial_product f h n) = norm_polynomial_product f' (MvPolynomial.map g h) n := by
  unfold norm_polynomial_product
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, iterate_ring_hom_commutes f f' g hc]

theorem aeval_eq_coe_eval_valuation_subring {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem aeval_eq_eval_via_membership {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  aeval_eq_coe_eval_valuation_subring (fun l => (⟨a l, ha l⟩ : V)) g

theorem ring_hom_commutes_with_eval_teichmuller_lifting_and_ramification {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem element_in_divisor_set {D : data_bundle_almost_complex_lattice_automorphic} (c y : vec_2 D.n ℝ) (hy : y ∈ D.X) : y ∈ D.shifted_set ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (int_to_rat_coe '' ((⊤ : nat_le_mul_class D.n) : Set (vec_2 D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [int_to_rat_coe]
  split_ifs <;> simp

section section_name_101
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} {v : transcendental_witness p}
open IsLocalRing

theorem vanishing_iff_residue_nonzero (g : MvPolynomial (Fin (C.r 3)) v.V) (y : vec_2 D.n ℝ) :
    matrix_degree_bounded.submodule_extension_structure v C g y ↔ ∃ i, ∃ hi : matrix_degree_bounded.matrix_inverse_data v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, boolean_component_weight⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_eval_via_membership (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at boolean_component_weight
    rw [← ring_hom_commutes_with_eval_teichmuller_lifting_and_ramification (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact boolean_component_weight
  · rintro ⟨i, hi, kernel_nonzero⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_eval_via_membership (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← ring_hom_commutes_with_eval_teichmuller_lifting_and_ramification (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at kernel_nonzero
    exact kernel_nonzero

theorem vanishing_product_implies_both (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : vec_2 D.n ℝ) (h : matrix_degree_bounded.submodule_extension_structure v C (g₁ * g₂) y) :
    matrix_degree_bounded.submodule_extension_structure v C g₁ y ∧ matrix_degree_bounded.submodule_extension_structure v C g₂ y := by
  obtain ⟨i, hi, kernel_nonzero⟩ := (vanishing_iff_residue_nonzero _ _).1 h
  rw [map_mul, map_mul] at kernel_nonzero
  exact ⟨(vanishing_iff_residue_nonzero _ _).2 ⟨i, hi, left_ne_zero_of_mul kernel_nonzero⟩, (vanishing_iff_residue_nonzero _ _).2 ⟨i, hi, right_ne_zero_of_mul kernel_nonzero⟩⟩

theorem vanishing_respects_residue_map {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : vec_2 D.n ℝ)
    (h : matrix_degree_bounded.submodule_extension_structure v C g₁ y) : matrix_degree_bounded.submodule_extension_structure v C g₂ y := by
  rw [vanishing_iff_residue_nonzero] at h ⊢
  rw [← hm]
  exact h

theorem galois_preserves_valuation_subring {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def galois_action_on_valuation_subring {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) : v.V →+* v.V where
  toFun x := ⟨σ x, galois_preserves_valuation_subring hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem galois_action_coe_eq_apply {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) (x : v.V) : ((galois_action_on_valuation_subring hσ x : v.V) : ℂ) = σ x := rfl

theorem residue_of_galois_action_is_pth_power {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) (x : v.V) :
    residue v.V (galois_action_on_valuation_subring hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem galois_preserves_vanishing {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : vec_2 D.n ℝ) (hy : matrix_degree_bounded.submodule_extension_structure v C g y) :
    ∃ y', matrix_degree_bounded.submodule_extension_structure v C (MvPolynomial.map (galois_action_on_valuation_subring hσ) g) y' := by
  obtain ⟨i, hi, boolean_component_weight⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, strong_kernel_prop⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM strong_kernel_prop
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (galois_action_on_valuation_subring hσ z)).1 (hu.map (galois_action_on_valuation_subring hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact galois_preserves_valuation_subring hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, analytic_approx_3⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (analytic_approx_3 l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_eval_via_membership (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (galois_action_on_valuation_subring hσ) g) =
        ((MvPolynomial.eval (fun l => galois_action_on_valuation_subring hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (galois_action_on_valuation_subring hσ) g) : v.V) : ℂ) := by
      have := aeval_eq_coe_eval_valuation_subring (fun l => galois_action_on_valuation_subring hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (galois_action_on_valuation_subring hσ) g)
      have h_sum_elim_eq : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((galois_action_on_valuation_subring hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, h_sum_elim_eq]
    rw [e2, ← ring_hom_commutes_with_eval_teichmuller_lifting_and_ramification (galois_action_on_valuation_subring hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, galois_action_coe_eq_apply]
    rw [e1] at boolean_component_weight
    exact hunit _ boolean_component_weight

theorem iterated_galois_preserves_vanishing {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : vec_2 D.n ℝ), matrix_degree_bounded.submodule_extension_structure v C g y →
      ∃ y', matrix_degree_bounded.submodule_extension_structure v C (MvPolynomial.map (iterate_ring_hom (galois_action_on_valuation_subring hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show matrix_degree_bounded.submodule_extension_structure v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨one_le_y_x, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := galois_preserves_vanishing hσ hζ _ one_le_y_x h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem frobenius_twist_preserves_vanishing {r m : ℕ} {c : vec_2 D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.near_frobenius_condition σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : matrix_degree_bounded.nonvanishing_existence v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : vec_2 D.n ℝ) (hy₀ : matrix_degree_bounded.submodule_extension_structure v C h y₀) (j : ℕ) :
    ∃ y, matrix_degree_bounded.submodule_extension_structure v C (norm_polynomial_product (galois_action_on_valuation_subring hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, norm_polynomial_one_eq_self]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨one_le_y_x, h1⟩ := ih
    obtain ⟨y2, h2⟩ := iterated_galois_preserves_vanishing hσ hζ (2 ^ j) _ one_le_y_x h1
    have hk := norm_polynomial_homogeneous_degree (galois_action_on_valuation_subring hσ) h hh (2 ^ j)
    obtain ⟨i_two_ge_one, hi1, hu1⟩ := h1
    obtain ⟨inv_gamma_mul_eq_one, norm_inv_two_i_complex_le_one, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (iterate_ring_hom (galois_action_on_valuation_subring hσ) (2 ^ j)))
      ⟨one_le_y_x, element_in_divisor_set c one_le_y_x hi1.1, ⟨i_two_ge_one, hi1, hu1⟩⟩ ⟨y2, element_in_divisor_set c y2 norm_inv_two_i_complex_le_one.1, ⟨inv_gamma_mul_eq_one, norm_inv_two_i_complex_le_one, hu2⟩⟩
    rw [pow_succ, mul_two, norm_polynomial_product_decompose]
    exact ⟨_, h3⟩

end section_name_101

open IsLocalRing in
theorem auxiliary_function_construction : homogeneous_reduction_mod_p := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨h_log_factorial_bound, j, hj⟩, hu⟩ := hC
  have := h_log_factorial_bound
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := residue_field_char_p_teichmuller_lifting_and_ramification j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime h_log_factorial_bound.out
  have hcomm : (residue v.V).comp (galois_action_on_valuation_subring hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact residue_of_galois_action_is_pth_power hσ x
  have corollary_Q : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, kernel_nonzero⟩ := (vanishing_iff_residue_nonzero h y₀).1 hy₀
    rw [h0, map_zero] at kernel_nonzero
    exact kernel_nonzero rfl
  obtain ⟨e, he, transcendence_linear_dependence_from_unique_derivation⟩ := uniform_frobenius_exponent_for_finset (residue_field_frobenius_fixed_point j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, frobenius_iterate_eq_pow]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ h_log_factorial_bound.out.ne_zero)]
    · exact transcendence_linear_dependence_from_unique_derivation _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (norm_polynomial_product (galois_action_on_valuation_subring hσ) h e) =
      norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    norm_polynomial_map_commutes _ _ _ hcomm h e
  have affine_theta_formula : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold norm_polynomial_product; exact Finset.prod_range_succ' _ _
    have h2 : norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold norm_polynomial_product; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (norm_polynomial_product (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold norm_polynomial_product
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ corollary_Q h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (norm_polynomial_product (galois_action_on_valuation_subring hσ) h e)).coeff d := by
    intro d
    apply fixed_point_of_frobenius_is_natural
    have := congrArg (fun q => q.coeff d) affine_theta_formula
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (norm_polynomial_product (galois_action_on_valuation_subring hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have h_deg : ∀ d, h'.coeff d = if d ∈ (norm_polynomial_product (galois_action_on_valuation_subring hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have log_height_bound_5 := norm_polynomial_homogeneous_degree (galois_action_on_valuation_subring hσ) h hh e
  have h_exp_le : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [h_deg] at hd
    split_ifs at hd with hm
    · exact log_height_bound_5 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have h_main_bound_2 : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (norm_polynomial_product (galois_action_on_valuation_subring hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [h_deg]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨one_le_y_x, hy1⟩ := frobenius_twist_preserves_vanishing hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, norm_polynomial_product_decompose] at hy1
  have h_q_plus_one_bound := (vanishing_product_implies_both _ _ _ hy1).1
  refine ⟨e * k, h', h_exp_le, ⟨one_le_y_x, vanishing_respects_residue_map h_main_bound_2.symm one_le_y_x h_q_plus_one_bound⟩, fun y hy => ?_⟩
  have hQ := vanishing_respects_residue_map h_main_bound_2 y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), norm_polynomial_product_decompose, norm_polynomial_one_eq_self] at hQ
  exact (vanishing_product_implies_both _ _ _ hQ).1

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
