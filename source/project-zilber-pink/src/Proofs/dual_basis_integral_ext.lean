import Proofs.valuation_subring_properties_5
import Proofs.derivation_pushout_constructions
import Proofs.ring_hom_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
open Matrix NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Box_g6_eval
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y : vec_2 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : frobenius_lift_framework.graded_structure s.N l} {ι B : Type} [CommRing B]

theorem equiv_transitive_derivation_integral_extension {n : ℕ} {a b c : sq_matrix n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem rational_in_adjoin_top (r : ℚ) : (r : W.F) ∈ ring_hom_agreement_on_vanishing_elements W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem adjoin_top_le_of_rationals_in (h : ∀ r : ℚ, (r : W.F) ∈ T) : ring_hom_agreement_on_vanishing_elements W.F ⊤ ≤ W.integral_closure_subring_valuation_subring_equivalence_2 T := integral_closure_le_of_mem fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem integral_element_in_subfield (o : W.growth_bound_structure O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := pade_approximation_main.general_block_matrix.ext (inclusion (subset_integral_closure (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.integral_closure_subring_valuation_subring_equivalence_2 T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := valuation_element_existence_derivation_integral_extension o
  have z : W.Z ⊤ i ≤ W.integral_closure_subring_valuation_subring_equivalence_2 T := Z_O_i_le_S (adjoin_top_le_of_rationals_in q) fun l => subset_integral_closure (f l)
  have t : ∀ b : W.integral_closure_subring_valuation_subring_equivalence_2 T, b.1 ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (integral_sub_measurable_bounded z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := Z_O_i_le_S (S := (k.toSubring.comap χ).map (W.integral_closure_subring_valuation_subring_equivalence_2 T).subtype) (fun x w => ⟨⟨x, adjoin_top_le_of_rationals_in q w⟩, c _ (integral_sub_measurable_bounded
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ subset_integral_closure (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => subset_integral_closure (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (adjoin_top_le_of_rationals_in (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion subset_integral_closure ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, integral_closure_monotone_valuation_subring_equivalence z hm⟩ ^ n * inclusion subset_integral_closure a) u
  have v : χ ⟨h, integral_closure_monotone_valuation_subring_equivalence z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, integral_closure_monotone_valuation_subring_equivalence (sup_le subset_integral_closure (adjoin_top_le_of_rationals_in q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def p_adic_valuation_bound_spectral_decomposition_core (r : W.S j ≤ S) (e : Fin s.m → jacobian_criterion_structure S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : jacobian_criterion_structure R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem p_adic_valuation_bound_spectral_decomposition_core.eq {r : W.S j ≤ S} {e} (h : p_adic_valuation_bound_spectral_decomposition_core r e) {φ : S →+* B} {δ : jacobian_criterion_structure B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → sq_matrix D.n ℚ) (ω : algebraic_closure_Q_in_C)
structure compatible_homomorphism_data (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : sq_matrix s.N B) (c' w : B) (δ : Fin s.m → jacobian_criterion_structure B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  map_ofReal_formula : ∀ i, c.map (pr i) = W.c j j' (α i)
  complement_wrt_subalgebra_sup : ∀ i, pr i w = algebraMap _ _ ω
  product_height : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def TransferData (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : sq_matrix s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : sq_matrix s.N B} {c' w : B} {δ : Fin s.m → jacobian_criterion_structure B}
  (A : W.main_axioms_valuation_subring_equivalence H N)
section
variable (z : compatible_homomorphism_data j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem compatible_homomorphism_data.sub_2 : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem compatible_homomorphism_data.le (g : TransferData μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : ring_hom_agreement_on_vanishing_elements W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.map_ofReal_formula, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.map_ofReal_formula i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.complement_wrt_subalgebra_sup i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem compatible_homomorphism_data.eta_properties (k : ∀ i, multiplier_structure D D d (α i)) : (W.P j).equivalence_conditions (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  localization_x z.inj z.product_height ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.map_ofReal_formula]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem compatible_homomorphism_data.graph_is_open (reg : ring_closure_property) (g : TransferData μ μ' ρ c c' w) (k : multiplier_structure D D d (α i)) (o : W.growth_bound_structure O L (W.i j) S) (o' : W.growth_bound_structure O L (W.i j') S') :
    (pr i).range ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ W.pS (α i) S' ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) ∧ W.growth_bound_structure ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (fixed_field_antitone (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (integral_closure_monotone_of_subset (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (ring_hom_agreement_on_vanishing_elements W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (fixed_field_antitone (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans subset_integral_closure))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.pi_maps_into_scaled_set k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans subset_integral_closure))
    (le_inf base_ring_in_fixed_field (le_sup_right.trans subset_integral_closure)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact det_approximable fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, valuation_triple_compatibility A k o o' (A.zeta_one_nonzero j) (A.zeta_one_nonzero j') (fun l => r' (A.f_in_S_j l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.sub_2 i).1 (z.sub_2 i).2.1 t.1 t.2⟩
theorem compatible_homomorphism_data.ev (g : TransferData μ μ' ρ c c' w) (k : multiplier_structure D D d (α i)) {ε ε'} (h : W.triplet_structure y ε) (h' : W.triplet_structure (transpose_2 (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (transpose_2 (α i) y) * le_pow_base_bound (α i) = c.map x * W.E j y := by
  have m := h.lift_zero_mem
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.lift_zmod_equidistribution_approximation r')
  obtain ⟨X, t⟩ := mat_inv_preserves_representation (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * le_pow_base_bound (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (le_pow_base_bound _), ← mul_integral_extension_automorphism_4,
        right_inv_2 k, one_integral_extension_automorphism, Matrix.mul_one]
    simpa [n] using congrArg det this
  let supported_by_K_only : sq_matrix s.N (W.L y) := of fun a b => ⟨_, (e a b).lift_zero_mem⟩
  have v := (A.loc y m).2 supported_by_K_only.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix supported_by_K_only = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show supported_by_K_only.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det supported_by_K_only] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.triplet_structure y x := Exists.intro _ <| exists_shift_adjusting m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).lift_zero_mem) (integral_closure_le_of_mem fun c _ => (A.equiv_algebraMap m c).lift_zero_mem)
    (fun a b => (e a b).lift_zero_mem) v)
  have P : ∀ b a, pr i b = a → W.set_indicator_representation y a _ := fun b a e => (congrArg (W.set_indicator_representation y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).is_lift_unique (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).is_lift_unique ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.complement_wrt_subalgebra_sup i)).is_lift_unique (A.equiv_algebraMap m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).is_lift_unique (P _ _ (congrFun₂ (z.map_ofReal_formula i) a b))))⟩
end
include A
theorem dvd_map (shift_deriv : ring_homomorphism_transfer) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, p_adic_valuation_bound_spectral_decomposition_core r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := shift_deriv _ _ _ ((((etale_eval2_hom_property _ _ _ (A.etale_and_subring j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : p_adic_valuation_bound_spectral_decomposition_core r e := fun R _ φ δ => (k e h).2 R φ _ (derivation_postcompose_is_derivation φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.etale_and_subring j).2.2.2.1 l _).symm.trans (by
    rw [((A.etale_and_subring j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem fin2_to_int_embedding (k : ∀ i, multiplier_structure D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : p_adic_valuation_bound_spectral_decomposition_core r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      compatible_homomorphism_data j j' α ω pr μ μ' ρ c c' w δ ∧ TransferData μ μ' ρ c c' w := by
  choose δ hδ using fun l => derivation_lifts_to_pi_type (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : sq_matrix s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : compatible_homomorphism_data j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := t
  have st : ∀ l, full_step (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := subring_membership_from (A.etale_and_subring j).2.1 (A.etale_and_subring j).2.2.1.1 (z.eta_properties A r r' k) (fun _ => t1 _) (fun _ => t2 _) opaque_implication_3 l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨sum_bounded_by_next_growth a, x _ fun i => ?_⟩,
      fun a b => ⟨opaque_implication_3 a b, v a b⟩, derivation_kernel_contains_inverse (det_approximable fun a b => ⟨opaque_implication_3 a b, v a b⟩) implies_four_properties z.un, implies_conjunction_of_properties, x _ fun _ => derivation_of_root_of_unity_is_zero _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => derivation_restricts_to_subring (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ sum_bounded_by_next_growth,
    of fun a b => ⟨_, opaque_implication_3 a b⟩, ⟨_, implies_four_properties⟩, ⟨_, implies_conjunction_of_properties⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, a_le_t_minus_invR_times_J_with_Q a b, rfl⟩, ⟨_, ackermann_bound_by_A, rfl⟩, _, iterate_ack_four_le_ack_six, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : transcendental_witness p} (P : W.valuation_subring_properties N v)
include P
theorem compatible_homomorphism_data.conjugate_sandwich_eq_id (z : compatible_homomorphism_data j j' α ω pr μ μ' ρ c c' w δ) (pt : embedding_existence_property) (co_exp_ad_eq_xi : period_axiom) (commute_conjugate_swap : galois_action_on_lattices) (r : W.valuation_subring_data_valuation_subring_equivalence v.V L j S) (r' : W.valuation_subring_data_valuation_subring_equivalence v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ local_data_structure_local_embedding_approximation_2 v D L e o α₀) (op : W.growth_bound_structure ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : algebraic_closure_Q_in_C), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : algebraic_closure_Q_in_C), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ local_data_structure_local_embedding_approximation_2 v D L e o α₀, ∃ y, W.triplet_structure y (x.comp μ) ∧
      W.triplet_structure (transpose_2 β y) (x.comp μ') ∧ W.E j' (transpose_2 β y) * le_pow_base_bound β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.sub_2 i).1) op
  have m := t.lift_zero_mem
  have m' := action_preserves_X_integral_extension_automorphism k.1 m
  have t : ∀ b a, pr i b = a → W.set_indicator_representation y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.set_indicator_representation y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.set_indicator_representation (transpose_2 (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.eigenframe_def S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).is_lift_unique (A.equiv_algebraMap m b))).symm.trans (h _ b rfl)
  have f' : W.eigenframe_def S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).is_lift_unique (A.equiv_algebraMap m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.lift_commute_and_matrix_identity σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := C_relation_eval_divisibility k₀ r.cocycle_ray_open.1.1 r.cocycle_ray_open.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := C_relation_eval_divisibility k₀ r.cocycle_ray_open.1.1 r.cocycle_ray_open.1.2 m'
  replace c₁ := relation_M_transitive c₁ c₀
  replace c₂ := relation_M_transitive c₂ c₀
  obtain ⟨v1, v2, -⟩ := co_exp_ad_eq_xi D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, bilinear_subadditivity, span_of_algebra_map_image, rfl⟩ := v1 _ a' k₂
  have g : W.triplet_structure y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.lift_commute_and_matrix_identity σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.triplet_structure (transpose_2 β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.lift_commute_and_matrix_identity σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := valuation_condition_from_subring_inclusion A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ bilinear_subadditivity).2 y' g.lift_zero_mem (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨bilinear_subadditivity, equiv_transitive_derivation_integral_extension ((v2 _ _ a' β k₂ span_of_algebra_map_image).2.2.1 p _ L rfl cp r.cocycle_ray_open.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ span_of_algebra_map_image (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').is_lift_unique ((commute_conjugate_swap D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ span_of_algebra_map_image).2.1 b b' _ (t _ _ (congrFun₂ (z.map_ofReal_formula i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem unit_from_congruence_mod_p (c : main_structure_valuation_subgroup_factorization p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem valuation_lt_one_when_divisible_by_p {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def saturation_set (a : refined_local_solution_data v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.is_pull_family x y E → x o.1 = ζ ^ o.2}
include A P
theorem p_adic_lift_bound (exists_compl_x : p_adic_completion_uniqueness) (sat : localization_property) {R : Type} [CommRing R] {δ : W.quaternion_structure v L R} {a : refined_local_solution_data v C s L} {ι : R →+* a.R} (h : compatibility_condition_extension_data_boundedness a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : saturation_set a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : algebraic_closure_Q_in_C), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, good_dim, commutator_maps_B_to_L, ⟨f, etale_and_subring, -⟩, -⟩ := (exists_compl_x p _ R _ P.pr.1 δ.to_onnf_abbrev).2 a.R ι h.cp
  have := δ.to_onnf_abbrev.2.2
  have := (RingEquiv.ofBijective _ commutator_maps_B_to_L).symm.toMulEquiv.isDomain _
  have property_B_monotone_in_R := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, orthogonal_pair_l, -⟩ := property_B_monotone_in_R 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have cast_vec_int_to_rat := (orbit_embedding v x₀).charZero
  have ev : ∀ {x y E}, a.is_pull_family x y E → ∀ b : δ.S, W.set_indicator_representation y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, int_to_rat_coe, t⟩ := linear_form_in_ideal (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 etale_and_subring).2.2)
  refine ⟨good_dim, cast_vec_int_to_rat, fun b u e w => ?_, q, int_to_rat_coe, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine unit_from_congruence_mod_p (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (valuation_lt_one_when_divisible_by_p ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := property_B_monotone_in_R _ c
    have r := ev o (inclusion δ.left_right_mul.le u)
    refine (valuation_lt_one_when_divisible_by_p g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.relation_kappa_a r.1 b).is_lift_unique (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.is_pull_family x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).is_lift_unique (u ▸ A.equiv_algebraMap (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.is_pull_family x y E} x₀ x (fun _ => krull_intersection_zero P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w orthogonal_pair_l).symm))).trans (w orthogonal_pair_l)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ algebraic_closure_Q_in_C).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap algebraic_closure_Q_in_C W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_integral_extension
