import Proofs.valuation_ring_lift
import Proofs.valuation_root_of_unity
import Proofs.galois_valuation_descent
import Proofs.gauss_sum_transcendence_2
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.N
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T Cardinal
variable {V : ValuationSubring ℂ} {p : ℕ}

theorem gamma_in_level3_implies_L_property : matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.is_good_transform := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main
theorem weight_div_mul_left {a b : ℂ} (h : a ∈ V) (l : V.valuation b < 1) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h)).trans_lt l
theorem valuation_prime_not_dvd (hp : p.Prime) (lt : V.valuation p < 1) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : V.valuation n = 1 :=
  (unit_mul_mem_iff V (intCast_mem V n)).2 fun z => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 h
    have := Valuation.map_add_lt _ (weight_div_mul_left (intCast_mem V a) lt) (weight_div_mul_left (intCast_mem V b) z)
    rw [show (a : ℂ) * p + b * n = 1 by exact_mod_cast e, map_one] at this
    exact this.false
theorem homogeneous_valuation_locus_equivalence : prime_division_valuation := by
  intro V p a hp lt q l h
  haveI : NumberField (⊥ : IntermediateField ℚ ℂ) := {}
  obtain ⟨b, m, e⟩ : ∃ b ∈ (⊥ : IntermediateField ℚ ℂ), V.valuation b = V.valuation a := by_contra fun n => by
    obtain ⟨σ, -, s, t⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.div_p_in_V ⊥ gamma_in_level3_implies_L_property V hp.ne_zero lt (mem_algebraicClosure_iff.1 q) fun b m e => n ⟨b, m, e⟩
    exact t (h σ fun c m k => by rw [pow_one]; exact s c k m)
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 m
  rw [eq_ratCast] at e
  have c : (b.den : ℂ) * b = b.num := by exact_mod_cast b.den_mul_eq_num
  obtain ⟨k, d⟩ : (p : ℤ) ∣ b.num := by_contra fun n => (valuation_prime_not_dvd hp lt n).not_lt (c ▸ weight_div_mul_left (natCast_mem V _) (e ▸ l))
  have u := valuation_prime_not_dvd hp lt (n := b.den) fun n => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes b.reduced (Int.natCast_dvd.1 ⟨k, d⟩) (Int.natCast_dvd_natCast.1 n))
  rw [← V.valuation_le_one_iff, map_div₀, ← e, show V.valuation b = V.valuation b.num by rw [← c, map_mul, ← Int.cast_natCast, u, one_mul], d, ← map_div₀, Int.cast_mul,
    Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), V.valuation_le_one_iff]
  exact intCast_mem V k

open dense_subfield_structure_def in
theorem square_root_field_closure_result : square_root_field_closure_property := by
  intro K N _ triangular_action_conditions
  haveI : NumberField K := {}
  obtain ⟨S, f, h⟩ := principal_ideal_pair K
  let n := dense_subfield_structure_def.mk (N : K) (Nat.cast_ne_zero.2 triangular_action_conditions.ne')
  obtain ⟨T, t⟩ := (unit_group_complement_rank (f.union (dvd_map n).support.finite_toSet)).1.1
  choose s e using fun x : isomorphism_data_affine_map_intertwining K => IsAlgClosed.exists_pow_nat_eq (u x).1 two_pos
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun x : T => s x.1.1) (by
    rintro _ ⟨x, rfl⟩
    exact IsIntegral.of_pow two_pos (by rw [e]; exact (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic K (u x.1.1).2).isIntegral))
  refine ⟨K ⊔ .adjoin ℚ (Set.range fun x : T => s x.1.1), inferInstance, fun b m k => ?_⟩
  generalize hL : K ⊔ IntermediateField.adjoin ℚ (Set.range fun x : T => s x.1.1) = L
  have l : K ≤ L := hL ▸ le_sup_left
  have a : ∀ x : U (S ∪ (dvd_map n).support)ᶜ, ∃ z ∈ L, z ^ 2 = u x.1 := fun x => by
    have : x ∈ Submodule.span ℤ (T : Set _) := t ▸ trivial
    induction this using Submodule.span_induction with
    | mem x m => exact ⟨_, (hL ▸ le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (⟨x, m⟩ : T))), e _⟩
    | zero => exact ⟨1, one_mem _, one_pow 2⟩
    | add x y _ _ i j =>
      obtain ⟨z, a, i⟩ := i
      obtain ⟨w, b, j⟩ := j
      exact ⟨z * w, mul_mem a b, by rw [mul_pow, i, j]; rfl⟩
    | smul c x _ i =>
      obtain ⟨z, a, i⟩ := i
      exact ⟨z ^ c, zpow_mem a c, by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, i]; simp [u]; exact (map_zpow₀ (algebraMap K ℂ) _ c).symm⟩
  obtain rfl | index_three := eq_or_ne b 0
  · exact zero_mem _
  let c := dense_subfield_structure_def.mk (⟨_, m⟩ : K) fun z => pow_ne_zero 2 index_three (congrArg Subtype.val z)
  obtain ⟨x, g⟩ := h ((dvd_map c).mapRange (· / 2) rfl)
  obtain ⟨z, a, i⟩ := a ⟨c - 2 • x, fun v m => by
    obtain ⟨O, o⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence (algebraMap K ℂ) (smul_linear_map v).valuationSubring
    have q : ∀ a b : K, smul_linear_map v a = smul_linear_map v b ↔ O.valuation a = O.valuation b := fun a b => by
      rw [le_antisymm_iff, (smul_linear_map v).isEquiv_valuation_valuationSubring, (smul_linear_map v).isEquiv_valuation_valuationSubring, ← le_antisymm_iff, ← o]
      exact matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence O _ a b
    obtain ⟨a, a1, a2⟩ := k O (by simpa using (q N 1).1 ((exists_gamma_beta_factorization (x := n)).1 (Finsupp.notMem_support_iff.1 fun z => m (.inr z)) |>.trans (map_one _).symm))
    let y := dense_subfield_structure_def.mk (⟨a, a1⟩ : K) fun z => index_three (by simpa [show a = 0 from congrArg Subtype.val z] using a2)
    have : prime_exponent_existence v c = prime_exponent_existence v (2 • y) := nonzero_points_card_eq.2 (((q _ _).2 (by rw [unit_val_nsmul]; simpa [c, y, u, dense_subfield_structure_def.mk] using a2)).trans val_eq_real)
    rw [map_sub, map_nsmul, g v fun z => m (.inl z), Finsupp.mapRange_apply, divisor_map_apply, this, map_nsmul]
    simp⟩
  have : b ^ 2 = (z * u x) ^ 2 := by
    rw [mul_pow, i, unit_val_div, unit_val_nsmul]
    exact congrArg Subtype.val (div_mul_cancel₀ (u c) (pow_ne_zero 2 (unit_val_ne_zero x))).symm
  obtain r | r := sq_eq_sq_iff_eq_or_eq_neg.1 this
  exacts [r ▸ mul_mem a (l (u x).2), r ▸ neg_mem (mul_mem a (l (u x).2))]

section
variable {W A : Type} [CommRing W] [CommRing A] {r : ℕ} {e e' : MvPowerSeries (Fin r) W →+* A} {t : A}
theorem c_vertex_element (F : MvPowerSeries (Fin r) W) : ∃ G : Fin r → MvPowerSeries (Fin r) W, F = C (constantCoeff F) + ∑ c, X c * G c ∧
    ∀ c, constantCoeff (G c) = coeff (.single c 1) F := by
  have : ∀ a : Fin r →₀ ℕ, ∃ n : ℕ, a ≠ 0 → ∃ c : Fin r, n = c ∧ a c ≠ 0 := fun a => by
    by_cases h : a = 0
    · exact ⟨0, fun n => absurd h n⟩
    · obtain ⟨c, h⟩ := Finsupp.ne_iff.1 h
      exact ⟨c, fun _ => ⟨c, rfl, h⟩⟩
  choose k h using this
  obtain ⟨G, g⟩ : ∃ G : Fin r → MvPowerSeries (Fin r) W, ∀ c a, coeff a (G c) =
    if k (a + .single c 1) = c then coeff (a + .single c 1) F else 0 := ⟨fun c a => _, fun _ _ => rfl⟩
  refine ⟨G, MvPowerSeries.ext fun a => ?_, fun c => ?_⟩
  · simp only [map_add, map_sum, X_def, coeff_monomial_mul, coeff_C, g, one_mul, Finsupp.single_le_iff]
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨c, e, n⟩ := h a z
    rw [if_neg z, zero_add, Finset.sum_eq_single c (fun d _ m => ?_) (by simp), if_pos (Nat.one_le_iff_ne_zero.2 n),
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero n)), if_pos e]
    split_ifs with i j
    exacts [absurd (Fin.ext (by rw [← j, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 i), e])) m, rfl, rfl]
  · obtain ⟨d, e, n⟩ := h (.single c 1) (by simp)
    rw [← coeff_zero_eq_constantCoeff_apply, g, zero_add, if_pos (e.trans (congrArg _ (Finsupp.single_apply_ne_zero.1 n).1))]
def col_dot_symm (F : MvPowerSeries (Fin r) W) := (c_vertex_element F).choose
theorem construction_in_ideal (F : MvPowerSeries (Fin r) W) (c) : constantCoeff (col_dot_symm F c) = coeff (.single c 1) F := (c_vertex_element F).choose_spec.2 c
theorem power_series_ring_hom_decomposition (e : MvPowerSeries (Fin r) W →+* A) (F : MvPowerSeries (Fin r) W) :
    e F = e (C (constantCoeff F)) + ∑ c, e (X c) * e (col_dot_symm F c) :=
  (congrArg e (c_vertex_element F).choose_spec.1).trans (by simp only [map_add, map_sum, map_mul, col_dot_symm])
theorem c_i_nonzero (x : ∀ b, t ∣ e (X b)) (F) : t ∣ e F - e (C (constantCoeff F)) := by
  rw [power_series_ring_hom_decomposition e F, add_sub_cancel_left]; exact Finset.dvd_sum fun c _ => (x c).mul_right _
theorem congr_pred {k : ℕ} (c : ∀ a, e (C a) = e' (C a)) (x : ∀ b, t ^ k ∣ e (X b) - e' (X b) ∧ t ∣ e' (X b)) :
    ∀ j ≤ k, ∀ F, t ^ j ∣ e F - e' F
  | 0, _, _ => by simp
  | j + 1, l, F => by
    rw [power_series_ring_hom_decomposition e F, power_series_ring_hom_decomposition e' F, c, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun b _ => ?_
    have := (((pow_dvd_pow t l).trans (x b).1).mul_right (e (col_dot_symm F b))).add
      (pow_succ' t j ▸ mul_dvd_mul (x b).2 (congr_pred c x j (by omega) (col_dot_symm F b)))
    convert this using 1; ring
theorem ev (f : W →+* A) (x : Fin r → A) (n : ∀ b, IsNilpotent (x b)) :
    ∃ e : MvPowerSeries (Fin r) W →+* A, (∀ a, e (C a) = f a) ∧ ∀ b, e (X b) = x b := by
  letI := f.toAlgebra
  have h : HasSubst fun b => (C (x b) : MvPowerSeries Unit A) := hasSubst_of_constantCoeff_nilpotent (by simpa)
  exact ⟨constantCoeff.comp (substAlgHom h).toRingHom, fun a => congrArg constantCoeff ((substAlgHom h).commutes a),
    fun b => congrArg constantCoeff (substAlgHom_X h b)⟩
theorem hensel_lift_nilpotent (f : W →+* A) {π : A} (z : IsNilpotent t) (top_level_sigma_equals_base : t ∣ π) (pp : t ∣ p) (G : Fin r → Fin r → MvPowerSeries (Fin r) W)
    (U : Matrix (Fin r) (Fin r) A) (u : (of fun b c => f (constantCoeff (G b c))) * U = 1) (S₀ : Fin r → A)
    (h : ∀ b, t ∣ S₀ b ^ p - ∑ c, f (constantCoeff (G b c)) * S₀ c) : ∃ (e : MvPowerSeries (Fin r) W →+* A) (S : Fin r → A),
    (∀ a, e (C a) = f a) ∧ ∀ b, e (X b) = π * S b ∧ t ∣ S b - S₀ b ∧ S b ^ p = ∑ c, e (G b c) * S c := by
  choose e e1 e2 using fun S : Fin r → A => ev f (fun b => π * S b) fun b => by
    obtain ⟨y, rfl⟩ := top_level_sigma_equals_base
    rw [mul_assoc]; exact (Commute.all _ _).isNilpotent_mul_right z
  have d : ∀ S F, t ∣ e S F - f (constantCoeff F) := fun S F => e1 S _ ▸ c_i_nonzero (fun b => e2 S b ▸ top_level_sigma_equals_base.mul_right _) F
  have : ∀ k, ∃ S, ∀ b, t ∣ S b - S₀ b ∧ t ^ (k + 1) ∣ S b ^ p - ∑ c, e S (G b c) * S c := fun k => by
    induction k with
    | zero =>
      refine ⟨S₀, fun b => ⟨by simp, ?_⟩⟩
      convert (h b).sub (Finset.dvd_sum (s := .univ) fun c _ => (d S₀ (G b c)).mul_right (S₀ c)) using 1
      · simp
      · simp only [sub_mul, Finset.sum_sub_distrib]; ring
    | succ k i =>
      obtain ⟨S, i⟩ := i
      obtain ⟨y, one_le_y_x, y2⟩ : ∃ y : Fin r → A, (∀ b, t ^ (k + 1) ∣ y b) ∧ ∀ b, ∑ c, f (constantCoeff (G b c)) * y c =
          S b ^ p - ∑ c, e S (G b c) * S c := ⟨U *ᵥ fun b => S b ^ p - ∑ c, e S (G b c) * S c,
        fun b => by rw [mulVec, dotProduct]; exact Finset.dvd_sum fun c _ => (i c).2.mul_left (U b c), congrFun ((mulVec_mulVec _ _ _).trans (by rw [u, one_mulVec]))⟩
      have y0_in_domain_X : ∀ b, t ∣ S b + y b - S b := fun b => by simpa using (dvd_pow_self t k.succ_ne_zero).trans (one_le_y_x b)
      refine ⟨S + y, fun b => ⟨by convert (y0_in_domain_X b).add (i b).1 using 1; simp only [Pi.add_apply]; ring, ?_⟩⟩
      have a1 := mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (n := p) (y0_in_domain_X b)).2 (pp.mul_right _)) (one_le_y_x b)
      have a2 := Finset.dvd_sum (s := .univ) fun c _ => (mul_dvd_mul (d (S + y) (G b c)) (one_le_y_x c)).add
        ((pow_succ' t (k + 1) ▸ congr_pred (e := e (S + y)) (e' := e S) (fun a => by rw [e1, e1]) (fun b => ⟨by
          rw [e2, e2, ← mul_sub, Pi.add_apply, add_sub_cancel_left, pow_succ']; exact mul_dvd_mul top_level_sigma_equals_base (one_le_y_x b),
          e2 S b ▸ top_level_sigma_equals_base.mul_right _⟩) _ le_rfl (G b c)).mul_right (S c))
      have a3 := geom_sum₂_mul (S b + y b) (S b) p
      rw [add_sub_cancel_left] at a3
      rw [pow_succ']
      convert a1.sub a2 using 1
      simp only [a3, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply, y2]; ring
  obtain ⟨N, z⟩ := z
  obtain ⟨S, i⟩ := this N
  exact ⟨e S, S, e1 S, fun b => ⟨e2 S b, (i b).1, sub_eq_zero.1 (zero_dvd_iff.1 (by simpa [pow_succ, z] using (i b).2))⟩⟩
end

abbrev joint_eigenvector (V : ValuationSubring ℂ) := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)
def E_ring_hom_W_to_O (V : ValuationSubring ℂ) : joint_eigenvector V →+* ℂ := (algebraMap algebraic_closure_Q_in_C ℂ).comp (joint_eigenvector V).subtype
theorem valuation_subring_to_complex_injective : Function.Injective (E_ring_hom_W_to_O V) := Subtype.val_injective.comp Subtype.val_injective
theorem mem_relation_subalgebra {σ : Type} {F : MvPowerSeries σ ℂ} : F ∈ (map (E_ring_hom_W_to_O V)).range ↔ lifting_data_pade_approximation_main V F ∧ ∀ a, coeff a F ∈ algebraic_closure_Q_in_C :=
  ⟨fun ⟨G, e⟩ => e ▸ ⟨fun a => (coeff a G).2, fun a => (coeff a G).1.2⟩, fun h => ⟨fun a => ⟨⟨_, h.2 a⟩, h.1 a⟩, rfl⟩⟩
theorem dvd_iff_valuation_le {a b : joint_eigenvector V} : b ∣ a ↔ V.valuation (E_ring_hom_W_to_O V a) ≤ V.valuation (E_ring_hom_W_to_O V b) :=
  (exists_congr fun _ => by rw [mul_comm, eq_comm, Subtype.ext_iff]; rfl).trans
    (((joint_eigenvector V).valuation_le_iff a b).symm.trans (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_le_comap_iff V _ _ _))
theorem vanishing_set_closure (R : Type) [CommRing R] [IsDomain R] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (j : R →+* Ω),
    Function.Injective j ∧ #Ω ≤ max #R ℵ₀ :=
  ⟨AlgebraicClosure (FractionRing R), _, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap R _),
    (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _), (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing R) _).trans
      (max_le_max (IsLocalization.cardinalMk_le (nonZeroDivisors R)) le_rfl)⟩
theorem pair_shift {B : Type} [CommRing B] (c : #B ≤ 𝔠) (f : joint_eigenvector V →+* B) (i : Function.Injective f) : ∃ g : B →+* ℂ, ∀ a, g (f a) = E_ring_hom_W_to_O V a := by
  obtain ⟨P, _, -, d⟩ := Ideal.exists_le_prime_disjoint ⊥ ((nonZeroDivisors (joint_eigenvector V)).map f) (Set.disjoint_left.2 fun _ z ⟨a, m, e⟩ =>
    nonZeroDivisors.ne_zero m (i (e.trans (z.trans (map_zero f).symm))))
  obtain ⟨Ω, _, _, j₀, j, c'⟩ := vanishing_set_closure (MvPolynomial ℂ (B ⧸ P))
  let q := j₀.comp (MvPolynomial.C.comp (Ideal.Quotient.mk P))
  have k : Function.Injective (q.comp f) := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun n => Set.disjoint_left.1 d
    (Ideal.Quotient.eq_zero_iff_mem.1 (MvPolynomial.C_eq_zero.1 (j (z.trans (map_zero _).symm)))) ⟨a, mem_nonZeroDivisors_of_ne_zero n, rfl⟩
  have := charZero_of_injective_ringHom k
  obtain ⟨ι⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1
    ((mk_le_of_injective (j.comp MvPolynomial.X_injective)).antisymm (c'.trans
      (max_le (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le (mk_quotient_le.trans (c.trans_eq mk_complex.symm)) le_rfl)
        (aleph0_le_mk _))) (aleph0_le_mk _)))))
  obtain ⟨σ, s⟩ := gamma_in_level3_implies_L_property algebraic_closure_Q_in_C.toSubfield (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.countable_subfield_of_algebraic_elements _ fun a h => mem_algebraicClosure_iff.1 h)
    (ι.symm.toRingHom.comp (IsFractionRing.lift (K := algebraic_closure_Q_in_C) k))
  exact ⟨(ι.symm.trans σ.symm).toRingHom.comp q, fun a => σ.symm_apply_eq.2
    ((s a.1).trans (congrArg ι.symm (IsFractionRing.lift_algebraMap k a))).symm⟩
theorem iterated_power_tower_bounded_height_finiteness (hp : p.Prime) (lt : V.valuation p < 1) {t : joint_eigenvector V} (t1 : V.valuation (E_ring_hom_W_to_O V t) < 1) : ∃ (A : ℕ → Type) (_ : ∀ n, CommRing (A n))
    (f : ∀ n, joint_eigenvector V →+* A n), (∀ n, IsNilpotent (f n t)) ∧ ∃ g : (∀ n, A n) →+* ℂ, ∀ a, g (Pi.ringHom f a) = E_ring_hom_W_to_O V a := by
  let f n := Ideal.Quotient.mk (Ideal.span {t ^ n})
  have upper_triangular_forces_zero_column : ∀ n, IsNilpotent (f n t) := fun n => ⟨n, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  exact ⟨_, _, f, upper_triangular_forces_zero_column, pair_shift (V := V) (B := ∀ n, _ ⧸ Ideal.span {t ^ n}) ((mk_le_of_surjective (f := fun (x : ℕ → joint_eigenvector V) n => f n (x n))
    (Function.Surjective.piMap fun n => Ideal.Quotient.mk_surjective)).trans (by
      rw [← power_def, mk_nat, ← continuum_power_aleph0]; exact power_le_power_right ((mk_le_of_injective valuation_subring_to_complex_injective).trans_eq mk_complex)))
    (Pi.ringHom f) ((injective_iff_map_eq_zero _).2 fun a k => by_contra fun n => by
      obtain ⟨m, i⟩ := valuation_power_decay hp V lt (mem_algebraicClosure_iff.1 a.1.2) (mem_algebraicClosure_iff.1 t.1.2)
        (fun z => n (Subtype.ext (Subtype.ext z))) t1
      have := dvd_iff_valuation_le.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun k m)))
      rw [map_pow, map_pow] at this
      exact i.not_ge this)⟩
set_option maxHeartbeats 800000 in
theorem main_consequence_ring_hom_extension_gluing : global_solution_property := by
  intro V p r π ψ S₀ O hp lt hπ hO h u
  obtain rfl : O = (map (E_ring_hom_W_to_O V)).range := Subring.ext fun F => (hO F).trans mem_relation_subalgebra.symm
  choose ψ e using fun b => (h b).1
  obtain rfl := funext e
  obtain ⟨S₀, rfl⟩ : ∃ S : Fin r → joint_eigenvector V, S₀ = fun b => E_ring_hom_W_to_O V (S b) := ⟨fun b => ⟨⟨_, (h b).2.2.2.1⟩, (h b).2.2.1⟩, rfl⟩
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have l : V.valuation π < 1 := (pow_lt_one_iff_of_nonneg zero_le' p1).1 (by rwa [← map_pow, hπ, Valuation.map_neg])
  have pi_ne_zero_3 : π ≠ 0 := by rintro rfl; simp [p1, hp.ne_zero] at hπ
  obtain ⟨π, rfl⟩ : ∃ w, π = E_ring_hom_W_to_O V w := ⟨⟨⟨π, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero p1)
    (hπ ▸ (isAlgebraic_nat p).neg))⟩, (V.valuation_le_one_iff π).1 l.le⟩, rfl⟩
  replace hπ : π ^ (p - 1) = -p := valuation_subring_to_complex_injective (by simpa using hπ)
  have z : ∀ b, constantCoeff (ψ b) = 0 := fun b => valuation_subring_to_complex_injective ((h b).2.1.trans (map_zero _).symm)
  let y : Option (Fin r) → joint_eigenvector V := fun o => o.elim π fun b => S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c
  obtain ⟨t, t1, t2⟩ : ∃ t, V.valuation (E_ring_hom_W_to_O V t) < 1 ∧ ∀ o, t ∣ y o := by
    obtain ⟨o, m⟩ := Finite.exists_max fun o => V.valuation (E_ring_hom_W_to_O V (y o))
    refine ⟨_, ?_, fun o => dvd_iff_valuation_le.2 (m o)⟩
    rcases o with _ | b
    exacts [l, by simpa [y] using (h b).2.2.2.2]
  obtain ⟨U, u⟩ := ((isUnit_iff_isUnit_det (of fun b c => coeff (.single c 1) (ψ b))).2 (isUnit_of_dvd_one (dvd_iff_valuation_le.2
    (by rw [RingHom.map_det, map_one, map_one]; exact u.ge)))).exists_right_inv
  obtain ⟨A, _, f, upper_triangular_forces_zero_column, g, hg⟩ := iterated_power_tower_bounded_height_finiteness hp lt t1
  choose E S e1 e2 g_inverse_lipschitz eventually_property_c_at_top using fun n => hensel_lift_nilpotent (p := p) (π := f n π) (f n) (upper_triangular_forces_zero_column n) (map_dvd _ (t2 none))
    (by simpa [hπ] using map_dvd (f n) ((t2 none).trans (dvd_pow_self π p1))) (fun b => col_dot_symm (ψ b)) (U.map (f n))
    (by simp only [construction_in_ideal]; exact (map_mul (f n).mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _))) (fun b => f n (S₀ b))
    fun b => by simpa [y, construction_in_ideal] using map_dvd (f n) (t2 (some b))
  have inverse_right_mul_eq_one : Function.Injective (map (σ := Fin r) (E_ring_hom_W_to_O V)) := fun F G h => MvPowerSeries.ext fun a => valuation_subring_to_complex_injective (congrArg (coeff a) h)
  let q := RingEquiv.ofBijective (map (σ := Fin r) (E_ring_hom_W_to_O V)).rangeRestrict ⟨fun F G h => inverse_right_mul_eq_one (congrArg Subtype.val h),
    RingHom.rangeRestrict_surjective _⟩
  obtain ⟨ε, hε⟩ : ∃ ε : (map (E_ring_hom_W_to_O V)).range →+* ℂ, ∀ F, ε (q F) = g fun n => E n F :=
    ⟨g.comp ((Pi.ringHom E).comp q.symm.toRingHom), fun F => congrArg (fun H => g fun n => E n H) (q.symm_apply_apply F)⟩
  refine ⟨ε, q.surjective.forall.2 fun F a k => ?_, q.surjective.forall₂.2 fun F G k => ?_, q.surjective.forall.2 fun F k => ?_⟩
  · obtain rfl : E_ring_hom_W_to_O V (constantCoeff F) = a := congrArg constantCoeff k
    rw [hε, ← hg, inverse_right_mul_eq_one (k.trans (map_C _ _).symm)]
    exact congrArg g (funext fun n => e1 n _)
  · have s : HasSubst fun b => X b ^ p + p • ψ b := hasSubst_of_constantCoeff_zero fun b => by simp [z, hp.ne_zero]
    obtain rfl : F = substAlgHom s G := inverse_right_mul_eq_one (k.trans (by rw [coe_substAlgHom, map_subst s]; simp; rfl))
    refine (hε _).trans ((congrArg g (funext fun n => ?_)).trans (hg (constantCoeff G)))
    refine (power_series_ring_hom_decomposition ((E n).comp (substAlgHom s).toRingHom) G).trans ?_
    refine (congrArg₂ _ ((congrArg (E n) ((substAlgHom s).commutes _)).trans (e1 n _)) (Finset.sum_eq_zero fun b _ =>
      mul_eq_zero_of_left ((congrArg (E n) (substAlgHom_X s b)).trans ?_) _)).trans (add_zero _)
    have : f n π ^ p = -p * f n π := by simpa [hπ] using congrArg (f n) (pow_sub_one_mul hp.ne_zero π).symm
    rw [map_add, map_pow, map_nsmul, power_series_ring_hom_decomposition (E n) (ψ b), z, map_zero, map_zero, e2, mul_pow, this, eventually_property_c_at_top]
    simp only [e2, zero_add, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun c _ => by ring
  have : ∀ n, ∃ m, E n F = f n (constantCoeff F) + f n π * (f n (∑ c, coeff (.single c 1) F * S₀ c) + f n t * m) := fun n => by
    obtain ⟨m, i⟩ := Finset.dvd_sum (s := .univ) fun c _ => ((g_inverse_lipschitz n c).mul_right (E n (col_dot_symm F c))).add
      ((c_i_nonzero (fun b => e2 n b ▸ (map_dvd _ (t2 none)).mul_right _) (col_dot_symm F c)).mul_left (f n (S₀ c)))
    refine ⟨m, ?_⟩
    rw [← i, power_series_ring_hom_decomposition (E n) F]
    simp only [e1, e2, map_sum, map_mul, construction_in_ideal, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
  choose m i using this
  have i : ε (q F) = _ := (hε F).trans (congrArg g (funext i : _ = Pi.ringHom f _ + Pi.ringHom f π * (Pi.ringHom f _ + Pi.ringHom f t * m)))
  simp only [map_add, map_mul g, hg] at i
  have a : (ε (q F) - E_ring_hom_W_to_O V (constantCoeff F)) / E_ring_hom_W_to_O V π - E_ring_hom_W_to_O V (∑ c, coeff (.single c 1) F * S₀ c) = E_ring_hom_W_to_O V t * g m := by
    rw [i, add_sub_cancel_left, mul_div_cancel_left₀ _ pi_ne_zero_3, add_sub_cancel_left]
  have w : ∀ a, E_ring_hom_W_to_O V a ∈ algebraic_closure_Q_in_C := fun a => a.1.2
  have b : E_ring_hom_W_to_O V t * g m ∈ algebraic_closure_Q_in_C := a ▸ sub_mem (div_mem (sub_mem k (w _)) (w _)) (w _)
  simp only [map_sum, map_mul] at a
  refine (congrArg V.valuation a).trans_lt (by_contra fun n => ?_)
  let w : joint_eigenvector V := ⟨⟨_, inv_mem b⟩, inv_mem' V n⟩
  have := ((Pi.isUnit_iff (x := 1 - Pi.ringHom f t * (m * Pi.ringHom f w))).2 fun n =>
    ((Commute.all _ _).isNilpotent_mul_right (upper_triangular_forces_zero_column n)).isUnit_one_sub).map g
  rw [map_sub, map_mul, map_mul, hg, hg, map_one, ← mul_assoc] at this
  exact this.ne_zero (sub_eq_zero.2 (mul_inv_cancel₀ fun z => n (by simp [z])).symm)

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.N
