import Proofs.galois_equivariant_subring
import Proofs.derivation_localization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism existence_large_set
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {p : ℕ} {v : transcendental_witness p} {j j' : Fin W.n} {𝓗 : Set (sq_matrix D.n ℚ)}
  {l N e : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N) {R R' U : Type} [CommRing R] [CommRing R'] [CommRing U]

def cod_restrict_ring_hom (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.kappa_in_S_j
def element_of_S_j (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.f_in_S_j l⟩
theorem coordinate_function_at_index_is_one : element_of_S_j A j (W.i j) = 1 := Subtype.ext (div_self (A.zeta_one_nonzero j))
theorem mackey_prime_characteristic : ∃ b, b * eval₂ (cod_restrict_ring_hom A j) (element_of_S_j A j) (W.U j) = 1 ∧ b.1 = (W.h (W.i j) j 1)⁻¹ := ⟨⟨_, (A.s_le_t_pow.1 le_rfl).2.2⟩, Subtype.ext
  ((congrArg (_ * ·) (eval₂_comp_left (W.S j).subtype (cod_restrict_ring_hom A j) (element_of_S_j A j) _)).trans (inv_mul_cancel₀ (A.gen j).2.1)), rfl⟩
theorem subring_contains_all_elements {T : Subring (W.S j)} (i : ∀ a b, a * b = 1 → b ∈ T → a ∈ T) (k : ∀ a, cod_restrict_ring_hom A j a ∈ T) (f : ∀ l, element_of_S_j A j l ∈ T) (a) : a ∈ T := by
  obtain ⟨b, u, w⟩ := mackey_prime_characteristic (j := j) A
  obtain ⟨_, m, e⟩ := (A.s_le_t_pow (S := T.map (W.S j).subtype)).2 ⟨⟨fun a => ⟨_, k a, rfl⟩, fun l => ⟨_, f l, rfl⟩⟩,
    ⟨_, i ⟨_, (A.s_le_t_pow.1 le_rfl).2.1⟩ N (Subtype.ext (inv_mul_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (natCast_mem T N), rfl⟩,
    _, i _ _ u (eval₂_mem (fun _ _ => k _) f), w⟩ a.2
  exact Subtype.ext e ▸ m
theorem ring_hom_ext_from_generators_derivation_transfer_character_space {μ ν : W.S j →+* R} (k : ∀ a, μ (cod_restrict_ring_hom A j a) = ν (cod_restrict_ring_hom A j a)) (f : ∀ l, μ (element_of_S_j A j l) = ν (element_of_S_j A j l)) : μ = ν :=
  RingHom.ext (subring_contains_all_elements A (T := μ.eqLocus ν) (fun a b u (w : _ = _) => left_inv_eq_right_inv (a := μ b) (by rw [← map_mul, u, map_one])
    (by rw [w, ← map_mul, mul_comm, u, map_one])) k f)
theorem subring_of_sup_contains_both {F : Type} [Field F] {S S' : Subring F} {T : Subring ↥(S ⊔ S')} (h : ∀ a, inclusion le_sup_left a ∈ T)
    (h' : ∀ a, inclusion le_sup_right a ∈ T) (a) : a ∈ T :=
  let ⟨_, m, e⟩ := sup_le (c := T.map (S ⊔ S').subtype) (fun b u => ⟨_, h ⟨b, u⟩, rfl⟩) (fun b u => ⟨_, h' ⟨b, u⟩, rfl⟩) a.2
  Subtype.ext e ▸ m
theorem algebraic_element_from_membership {S : Subring W.F} {a : S} {O} (m : a.1 ∈ ring_hom_agreement_on_vanishing_elements W.F O) : IsAlgebraic ℤ a :=
  (isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (integral_element_is_algebraic_derivation_transfer_character_space m)

variable {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* Q} {G : Fin (C.r 3) → Q}
variable (μ G j') in
structure morphism_uniqueness_structure {T : Type} [CommRing T] (lam : Q →+* T) (φ' : W.S j' →+* T) (d : Fin s.m → Derivation ℤ T T) (c : sq_matrix s.N T) : Prop where
  mor : (W.P j).equivalence_conditions (lam.comp (μ.comp (inclusion le_sup_left))) (W.P j') φ' d c
  shift_deriv : ∀ (R : Type) [CommRing R] (β : T →+* R) δ, is_derivation_subring_filter_adjoin β δ → (∀ b, δ (lam (μ (inclusion le_sup_left ((W.P j).t b)))) = 0) → ∀ r, δ r = 0
  ev : ∀ y β (z : T →+* ℂ) a b w, (∀ q : Q, W.set_indicator_representation y (q.1 β) (z (lam q))) → W.set_indicator_representation y (W.c j j' β a b) w → z (c a b) = w
  ext : ∀ (R' : Type) [CommRing R'] (η : Q →+* R') (η' : W.S j' →+* R'), ∃ m : sq_matrix s.N R', ∀ (R : Type) [CommRing R] (Λ : R' →+* R),
    (∀ l, Λ (η (G l)) = Λ (η (G (W.i j'))) * Λ (η' (element_of_S_j A j' l))) → (∀ a, Λ (η (μ (inclusion le_sup_left (cod_restrict_ring_hom A j a)))) = Λ (η' (cod_restrict_ring_hom A j' a))) →
      ∃ β : T →+* R, β.comp lam = Λ.comp η ∧ β.comp φ' = Λ.comp η' ∧ c.map β = m.map Λ
theorem generator_evaluation_formula (t : Stab v C e 𝓗) (T : good_subring_structure Q μ G) (β : 𝓗) (l) : (G l).1 β = (G (W.i j')).1 β * W.π β (element_of_S_j A j' l) := by
  have := A.zeta_alpha_nonzero (t _ β.2).1 (A.zeta_one_nonzero j')
  rw [T.g, T.g]; exact ((congrArg _ (A.pi_of_f_equals_zeta_ratio (t _ β.2).1 _ l)).trans (by field_simp)).symm
theorem to_rat_alg_hom (t : Stab v C e 𝓗) (T : good_subring_structure Q μ G) : ∃ (T : Type) (_ : CommRing T) (lam : Q →+* T), ∃ φ' d c, morphism_uniqueness_structure j' A μ G lam φ' d c := by
  obtain ⟨m, hc, hp⟩ := T.h j'
  have u : IsUnit fun β : 𝓗 => W.h (W.i j) j' β := Pi.isUnit_iff.2 fun β => (A.h_alpha_nonzero (t _ β.2).1 (A.zeta_one_nonzero j)).isUnit
  have u' : IsUnit (inclusion (subring_le_integral_closure_derivation_transfer_character_space m) ⟨_, m⟩) := let ⟨g, k⟩ := u.exists_right_inv; .of_mul_eq_one ⟨g, 1, by simp [k]⟩ (Subtype.ext k)
  have st : ∀ b, ∀ q ∈ property_N m, (fun β => W.d j b (q β)) ∈ property_N m := fun b q ⟨n, k⟩ => ⟨n + n, by
    convert sub_mem (mul_mem (pow_mem m n) (T.d b _ k)) (mul_mem (T.d b _ (pow_mem m n)) k) using 1
    ext β; simp only [Pi.mul_apply, Pi.sub_apply, Derivation.leibniz, smul_eq_mul, pow_add]; ring⟩
  let φ' : W.S j' →+* property_N m := (Pi.ringHom fun β : 𝓗 => (W.π β : W.F →+* W.F).comp (W.S j').subtype).codRestrict _ fun a => hp a a.2
  let d : Fin s.m → Derivation ℤ (property_N m) (property_N m) := fun b => .mk' (AddMonoidHom.mk' (fun q => ⟨_, st b q.1 q.2⟩) fun _ _ =>
    Subtype.ext (_root_.funext fun β => map_add (W.d j b) _ _)).toIntLinearMap fun _ _ => Subtype.ext (_root_.funext fun β => (W.d j b).leibniz _ _)
  let pr : 𝓗 → property_N m →+* W.F := fun β => (Pi.evalRingHom _ β).comp (property_N m).subtype
  have i : ∀ a b, (∀ β, pr β a = pr β b) → a = b := fun a b h => Subtype.ext (_root_.funext h)
  have nat_poly_bound_growth_bound_predicates : ∀ r : property_N m, ∃ (n : ℕ) (q : Q), inclusion (subring_le_integral_closure_derivation_transfer_character_space m) ⟨_, m⟩ ^ n * r = inclusion (subring_le_integral_closure_derivation_transfer_character_space m) q := fun ⟨r, n, k⟩ => ⟨n, ⟨_, k⟩, rfl⟩
  refine ⟨property_N m, _, inclusion (subring_le_integral_closure_derivation_transfer_character_space m), φ', d, of fun a b => ⟨_, (hc a b).1⟩, faithful_family_descent pr i (fun _ _ _ => rfl) (.of_mul_eq_one
    (of fun a b => ⟨_, (hc a b).2⟩) (Matrix.ext fun a b => i _ _ fun β => (RingHom.map_matrix_mul _ _ a b (pr β)).trans (congrFun₂
      ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ (t _ β.2).1).1.lie.1)).trans (map_one (pr β).mapMatrix).symm) a b)))
    fun β => ?_, fun R _ β δ k z r => ?_, fun y β z a b w h k => ?_, fun R' _ η η' => ?_⟩
  · rw [show (pr β).comp _ = (W.S j).subtype from RingHom.ext fun a => T.mu _ β]; exact (A.hk j j' _ _ (t _ β.2).1).1
  · have matrix_right_inverse := derivation_composition_preserved k (inclusion (subring_le_integral_closure_derivation_transfer_character_space m))
    have matrix_left_inverse := derivation_composition_preserved matrix_right_inverse μ
    have integer_matrix_one := derivation_vanishes_via_etale T.etale_and_subring.1 matrix_right_inverse (subring_of_sup_contains_both (T := proj_second_component matrix_left_inverse) (error_bound_for_injective_evaluation (A.etale_and_subring j).1 (derivation_composition_preserved matrix_left_inverse _) z) fun a =>
      derivation_vanishes_on_algebraic_elements_derivation_transfer_character_space (F := fixed_subfield_def W v) (derivation_composition_preserved matrix_left_inverse (inclusion le_sup_right)) (algebraic_element_from_membership (S := ring_hom_agreement_on_vanishing_elements _ _) a.2))
    obtain ⟨n, q, o⟩ := nat_poly_bound_growth_bound_predicates r
    have := (k.2 _ r).symm.trans ((congrArg δ o).trans (integer_matrix_one q))
    rw [show δ _ = 0 from (proj_second_component k).pow_mem (integer_matrix_one ⟨_, m⟩) n, zero_mul, add_zero] at this
    exact ((u'.pow n).map β).mul_right_eq_zero.1 this
  · obtain ⟨n, q, o⟩ := nat_poly_bound_growth_bound_predicates ⟨_, (hc a b).1⟩
    refine ((u'.map z).pow n).mul_left_cancel (((congrArg (· * _) (map_pow z _ n)).symm.trans (map_mul z _ _).symm).trans ?_)
    exact (congrArg z o).trans ((h q).is_lift_unique ((congrArg (W.set_indicator_representation y · _) (congrArg (pr β) o)).mp (((h ⟨_, m⟩).pow n).mul k)))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (T.sp.ge trivial : (1 : Q) ∈ _)
  obtain ⟨k, sc⟩ := A.eval2_U_j_scaling j'
  obtain ⟨b, hb, -⟩ := mackey_prime_characteristic (j := j') A
  choose n q o using fun a b => nat_poly_bound_growth_bound_predicates ⟨_, (hc a b).1⟩
  refine ⟨of fun x y => ((∑ l, η (a l) * η' (element_of_S_j A j' l)) ^ k * η' b) ^ n x y * η (q x y), fun R _ Λ h h' => ?_⟩
  have g1 : Λ (η (G (W.i j'))) * Λ (∑ l, η (a l) * η' (element_of_S_j A j' l)) = 1 := by
    rw [← map_one Λ, ← map_one η, ← ha]
    simp only [map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h l]; ring
  have g2 : Λ ((∑ l, η (a l) * η' (element_of_S_j A j' l)) ^ k * η' b) * Λ.comp η ⟨_, m⟩ = 1 := by
    rw [show (⟨_, m⟩ : Q) = eval₂ ((μ.comp (inclusion le_sup_left)).comp (cod_restrict_ring_hom A j)) G (W.U j') from Subtype.ext (_root_.funext fun β =>
      ((eval₂_comp_left ((Pi.evalRingHom _ β).comp Q.subtype) _ _ _).trans (congrArg₂ (eval₂ · · _) (RingHom.ext fun a => T.mu _ β)
        (_root_.funext (T.g · β)))).symm), eval₂_comp_left, show (Λ.comp η).comp _ = (Λ.comp η').comp (cod_restrict_ring_hom A j') from RingHom.ext h',
      show Λ.comp η ∘ G = _ from _root_.funext h, sc, show eval₂ _ (fun x => Λ (η' (element_of_S_j A j' x))) _ = _ from
        (eval₂_comp_left (Λ.comp η') _ (element_of_S_j A j') _).symm, map_mul, map_pow,
      mul_mul_mul_comm, ← mul_pow, mul_comm (Λ _), g1, one_pow, one_mul]
    exact (map_mul (Λ.comp η') _ _).symm.trans ((congrArg _ hb).trans (map_one _))
  obtain ⟨β, f⟩ := ring_hom_extend_to_integral_closure m u (Λ.comp η) (.of_mul_eq_one_right _ g2)
  have f' := RingHom.congr_fun f
  refine ⟨β, f, ring_hom_ext_from_generators_derivation_transfer_character_space A (fun a => (congrArg β (i _ _ fun β => (A.pi_fixes_kappa a).trans (T.mu (inclusion le_sup_left (cod_restrict_ring_hom A j a)) β).symm)).trans ((f' _).trans (h' a)))
    fun l => (IsUnit.of_mul_eq_one _ g1).mul_left_cancel ?_, Matrix.ext fun x y => ?_⟩
  · exact ((congrArg (· * _) (f' _)).symm.trans ((map_mul β _ _).symm.trans (congrArg β (i _ _ fun β => (generator_evaluation_formula A t T β l).symm)))).trans
      ((f' _).trans (h l))
  have := (congrArg β (o x y)).trans (f' _)
  rw [map_mul, map_pow, show β _ = _ from f' _] at this
  rw [map_apply, map_apply, of_apply, of_apply, map_mul, map_pow, show Λ (η _) = _ from this.symm, ← mul_assoc, ← mul_pow, g2, one_pow, one_mul]

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
