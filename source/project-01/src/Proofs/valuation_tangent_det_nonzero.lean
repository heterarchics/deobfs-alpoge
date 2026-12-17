import Proofs.diophantine_axiom_framework
import Proofs.valuation_subring_transfer_3
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing Matrix

namespace ideal_saturation_main_theorems.equivariant_pair_congruence
variable {N n d a b e : ℕ} {A k E : Type} [CommRing A] [Field k] [Field E] {I I' : Ideal (exponential_map_posdef N A)} {γ : atom_collection N n a A} {g : Matrix (Fin N) (Fin N) A}

theorem val {B C : Type} [CommRing B] [CommRing C] {f : A →+* B} (j : B →+* C) {x : Fin N → B} {w : Fin (n + 1) → Fin N → B} {c : B}
    (h : Val e γ f x w c) : Val e γ (j.comp f) (fun i => j (x i)) (fun i l => j (w i l)) (j c) := fun l S => by
  rw [← hom_eval₂, h l S, map_mul, map_mul, map_pow, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => j.map_det _)

theorem on {ψ : A →+* k} (j : k →+* E) {z : Fin N → k} (h : is_pull_family I (j.comp ψ) fun i => j (z i)) : is_pull_family I ψ z :=
  ⟨fun u => h.1 (funext fun i => by rw [u]; exact map_zero j), fun f m => (map_eq_zero j).1 ((hom_eval₂ _ _ _ _).trans (h.2 f m))⟩

theorem perm_from_sum_elim {ψ : A →+* k} (j : k →+* E) {z t : Fin N → k} (h : t ∈ base_to_add_hom I ψ z) : (fun i => j (t i)) ∈ base_to_add_hom I (j.comp ψ) fun i => j (z i) := fun f m => by
  have := congrArg j (h f m)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]).trans this

section
variable [Algebra k E] [PerfectField k] (pointwise_subset_of_family_eq : saturation_axioms) (shift_deriv : derivation_extension_from_jacobian_ideal_saturation_main_theorems_2) (dom : prime_ideal_determined_by_derivations) {ρ : A →+* k} (hρ : Function.Surjective ρ)
  (can : exists_good_kahler_form n a b e I γ) (mod : entropy_axioms_full n d a b I') {ψ : A →+* E} (hψ : (algebraMap k E).comp ρ = ψ) {x : Fin N → E}
  (o : is_pull_family I ψ x) (o' : is_pull_family I' ψ (g.map ψ *ᵥ x)) (nat_log_eval : ∀ t ∈ base_to_add_hom I ψ x, g.map ψ *ᵥ t = 0 → t = 0)
  (hP : ∀ f, eval₂ ψ x f = 0 → ∃ h, eval₂ ψ x h ≠ 0 ∧ h * f ∈ I ⊔ (RingHom.ker ρ).map C)
include pointwise_subset_of_family_eq shift_deriv dom hρ can mod hψ o o' nat_log_eval hP

theorem det_nonzero_adjoin (prod_type_decidable : IntermediateField.adjoin k (Set.range x) = ⊤) : ρ g.det ≠ 0 := by
  obtain ⟨u, c, li, sp, -⟩ := can.2 E ψ x o.1 o.2
  have ev : ∀ (z : Fin N → E) q, aeval z (MvPolynomial.map ρ q) = eval₂ ψ z q := fun z q => by rw [aeval_def, eval₂_map, hψ]
  have ex : ∀ i, ∃ D : Derivation k E E, ∀ l, D (x l) = u i l := fun i => shift_deriv N k E x (u i) prod_type_decidable fun f hf => by
    obtain ⟨f, rfl⟩ := map_surjective ρ hρ f
    rw [ev] at hf
    obtain ⟨h, h0, m⟩ := hP f hf
    obtain ⟨p, morphism_lift_with_section, q, int_to_mv_polynomial_map, s⟩ := Submodule.mem_sup.1 m
    have q0 : MvPolynomial.map ρ q = 0 := (MvPolynomial.ker_map ρ).ge int_to_mv_polynomial_map
    have s' : MvPolynomial.map ρ p = MvPolynomial.map ρ h * MvPolynomial.map ρ f := by rw [← map_mul, ← s, map_add, q0, add_zero]
    have t : ∀ j, eval₂ ψ x (pderiv j p) = eval₂ ψ x h * aeval x (pderiv j (MvPolynomial.map ρ f)) := fun j => by
      rw [← ev, ← pderiv_map, s', pderiv_mul, map_add, map_mul, map_mul, ev x f, hf, mul_zero, zero_add, ev]
    have z : ∑ j, eval₂ ψ x (pderiv j p) * u i j = 0 := sp.subset (Submodule.subset_span ⟨i, rfl⟩) p morphism_lift_with_section
    simp only [t, mul_assoc, ← Finset.mul_sum] at z
    exact (mul_eq_zero.1 z).resolve_left h0
  choose D hD using ex
  obtain ⟨P, pp, hP', lin⟩ := mod.integral k ρ
  obtain rfl : P = saturation_2 (I'.map (MvPolynomial.map ρ)) := Ideal.ext hP'
  obtain ⟨e', γ', mulvec_injective_cancellation⟩ := mod.canonical
  have S := pointwise_subset_of_family_eq N k (I'.map (MvPolynomial.map ρ))
  have S' := (pointwise_subset_of_family_eq N A I').2.2.2.2.2.2 k ρ
  have c2 := (S.2.2.2.2.2.1 n a b e' _).2 (S'.2.2.1 n a b e' γ' mulvec_injective_cancellation)
  have one_le_two_pow_nat := (S.2.2.2.1 E (algebraMap k E) _).1.2 ((S'.2.1 E (algebraMap k E) (g.map ψ *ᵥ x)).1.2 (by rw [hψ]; exact o'))
  have hψ' : ∀ r, ψ r = algebraMap k E (ρ r) := fun r => by rw [← hψ]; rfl
  have dyadic_divisibility : (fun i j => D i ((g.map ψ *ᵥ x) j)) = (g.map ψ).mulVecLin ∘ u := funext fun i => funext fun j => by
    show D i (∑ l, ψ (g j l) * x l) = ∑ l, ψ (g j l) * u i l
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ', ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul, hD]
  intro z
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, ratio_le_sum_cross⟩ := exists_vecMul_eq_zero_iff.2 z
  have m := dom N n k E _ (g.map ψ *ᵥ x) D pp (fun K _ φ y h => (c2.2 K φ y h.1 h.2).imp fun w ⟨_, h⟩ => ⟨h.1, h.2.1⟩) one_le_two_pow_nat.2
    (dyadic_divisibility ▸ li.map (Submodule.disjoint_def.2 fun t m z => nat_log_eval t (sp.subset m) z)) (∑ i, C (v i) * X i) (by
      have : (algebraMap k E ∘ v) ᵥ* g.map ψ = 0 := funext fun j => by
        have := (algebraMap k E).map_vecMul (ρ.mapMatrix g) v j
        rw [ratio_le_sum_cross, Pi.zero_apply, map_zero] at this
        rw [← hψ]
        exact this.symm
      simp only [map_sum, map_mul, aeval_C, aeval_X]
      exact (dotProduct_mulVec (algebraMap k E ∘ v) _ x).trans (by rw [this, zero_dotProduct]))
  have integral_operator_analytic := lin _ m (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)
  exact v0 (funext fun i => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i 1)) integral_operator_analytic)

theorem card_product_bound_T : ρ g.det ≠ 0 := by
  obtain ⟨F, _, _, j, z, hj, rfl, prod_type_decidable⟩ := top (k := k) x
  obtain rfl : j.comp ((algebraMap k F).comp ρ) = ψ := by rw [← hψ, ← hj, RingHom.comp_assoc]
  refine det_nonzero_adjoin pointwise_subset_of_family_eq shift_deriv dom hρ can mod rfl (on j o) (on j (by rw [sigma_fst_is_type_fn]; exact o')) (fun t m u => ?_) (fun f u => ?_) prod_type_decidable
  · have := nat_log_eval _ (perm_from_sum_elim j m) (by
      rw [← sigma_fst_is_type_fn, u]
      exact funext fun _ => map_zero _)
    exact funext fun i => (map_eq_zero j).1 (congrFun this i)
  · obtain ⟨h, h0, m⟩ := hP f (by rw [← hom_eval₂, u, map_zero])
    exact ⟨h, fun w => h0 (by rw [← hom_eval₂, w, map_zero]), m⟩

end

theorem from_avg (pointwise_subset_of_family_eq : saturation_axioms) (vb : valuation_axiom_system) (shift_deriv : derivation_extension_from_jacobian_ideal_saturation_main_theorems_2) (dom : prime_ideal_determined_by_derivations) (drop_prefix_x : valuation_witness_basis_over_subring) {e' : ℕ} {L F : Type} [Field L] [Field F]
    {O : ValuationSubring L} [PerfectField (ResidueField O)] {V : ValuationSubring F} {I I' P : Ideal (exponential_map_posdef N O)} {γ γ' : atom_collection N n a O}
    {g : Matrix (Fin N) (Fin N) O} {c₀ : O} (can : exists_good_kahler_form n a b e I γ) (mulvec_injective_cancellation : exists_good_kahler_form n a b e' I' γ')
    (rel : simultaneous_vanishing_simultaneous_vanishing_lift e e' I I' γ γ' O.subtype (g.map O.subtype) c₀) (π : exponential_map_posdef N O →+* V) (pi_ne_zero_3 : ∀ q ∈ I, π q = 0) (fl : ∀ u, π (C u) = 0 → u = 0)
    (h_valuation_lt_one : ∀ q, IsUnit (π q) ↔ q ∉ P) (action_end : (maximalIdeal O).map C ≤ P) {i₀ : Fin N} (linear_poly_t : ∑ i, C (g i₀ i) * X i ∉ P)
    (red : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal O).map C) : IsUnit c₀ ∧ (0 < a → entropy_axioms_full n d a b I' → IsUnit g.det) := by
  obtain ⟨f, hf⟩ : ∃ f : O →+* V, f = π.comp C := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin N → V, x = fun i => π (X i) := ⟨_, rfl⟩
  have ev : ∀ q, eval₂ f x q = π q := fun q => by rw [hf, hx]; exact (map_mvPolynomial_eq_eval₂ π q).symm
  have pointwise_family_implies_global : ∀ u, f u = π (C u) := fun u => by rw [hf]; rfl
  have loc : IsLocalHom f := ⟨fun r u => by_contra fun w => (h_valuation_lt_one _).1 (pointwise_family_implies_global r ▸ u) (action_end (Ideal.mem_map_of_mem _ w))⟩
  have proper_subgroup_existence : Function.Injective (V.subtype.comp f) :=
    V.subtype_injective.comp ((injective_iff_map_eq_zero f).2 fun u z => fl u (pointwise_family_implies_global u ▸ z))
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* F, φ.comp O.subtype = V.subtype.comp f :=
    ⟨IsFractionRing.lift proper_subgroup_existence, RingHom.ext fun r => IsFractionRing.lift_algebraMap proper_subgroup_existence r⟩
  have uy : IsUnit ((g.map f *ᵥ x) i₀) := by
    have := (h_valuation_lt_one _).2 linear_poly_t
    rw [← ev, eval₂_sum] at this
    simp only [eval₂_mul, eval₂_C, eval₂_X] at this
    exact this
  have coordinate_condition_implies_unit_variable : ∃ i, IsUnit (x i) := (exists_of_isUnit_sum (s := Finset.univ) (f := fun i => f (g i₀ i) * x i) uy).imp fun i h => isUnit_of_mul_isUnit_right h.2
  have sup_valuation_of_finite_family : ∀ q ∈ I, eval₂ f x q = 0 := fun q m => (ev q).trans (pi_ne_zero_3 q m)
  have eval_vanishing : ∀ {K : Type} [Field K] (j : V →+* K) {J : Ideal (exponential_map_posdef N O)} {z : Fin N → V}, (∃ i, IsUnit (z i)) → (∀ q ∈ J, eval₂ f z q = 0) →
      is_pull_family J (j.comp f) fun i => j (z i) := fun j J z ⟨i, u⟩ h =>
    ⟨fun w => (u.map j).ne_zero (congrFun w i), fun q m => by rw [← hom_eval₂, h q m, map_zero]⟩
  obtain ⟨w, c, v1, f1, f2, -⟩ := drop_prefix_x N n a b e O F V f I γ x can coordinate_condition_implies_unit_variable sup_valuation_of_finite_family
  have R := rel F φ (fun i => V.subtype (x i)) fun i j => V.subtype (w i j)
  have block_map : (g.map O.subtype).map φ = g.map (V.subtype.comp f) := by
    rw [← hφ]
    rfl
  rw [hφ, block_map] at R
  simp only [← sigma_fst_is_type_fn f V.subtype g] at R
  obtain ⟨r1, r2, real_inequality_convexity⟩ := R (eval_vanishing V.subtype coordinate_condition_implies_unit_variable sup_valuation_of_finite_family) f1
  have valuation_span_power_height_bound : ∀ q ∈ I', eval₂ f (g.map f *ᵥ x) q = 0 := fun q m =>
    V.subtype_injective ((hom_eval₂ q f V.subtype _).trans ((r1.2 q m).trans (map_zero V.subtype).symm))
  obtain ⟨w', c', v2, pair_three_eq_not, pair_four_eq_and, la⟩ := drop_prefix_x N n a b e' O F V f I' γ' _ mulvec_injective_cancellation ⟨i₀, uy⟩ valuation_span_power_height_bound
  choose M hM using fun i => la (g.map f *ᵥ w i) (r2.2.subset (Submodule.subset_span ⟨i, rfl⟩))
  have hj : ∀ {K : Type} [Field K] (j : V →+* K) i, (fun l => j ((g.map f *ᵥ w i) l)) = ∑ s, (j.mapMatrix (Matrix.of M)) i s • fun l => j (w' s l) :=
    fun j i => funext fun l => by
      rw [hM, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul j _ _
  have B := vb N n a e' O F γ' (V.subtype.comp f) (fun i => V.subtype ((g.map f *ᵥ x) i)) fun i l => V.subtype (w' i l)
  have v3 := real_inequality_convexity _ (val V.subtype v1)
  rw [(funext (hj V.subtype) : (fun i l => V.subtype ((g.map f *ᵥ w i) l)) = _)] at v3
  have q := B.2.1 r1.1 pair_three_eq_not.1 _ _ ((B.1 _ _).1 v3) (val V.subtype v2)
  rw [show φ c₀ = V.subtype (f c₀) from RingHom.congr_fun hφ c₀, ← RingHom.map_det, ← map_pow, ← map_mul, ← map_mul] at q
  have un : IsUnit (f c₀ * c * (Matrix.of M).det ^ a) := V.subtype_injective q ▸ c'.isUnit
  refine ⟨(isUnit_map_iff f _).1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left un)), fun a0 mod => ?_⟩
  have matrix_fderiv := ((isUnit_pow_iff a0.ne').1 (isUnit_of_mul_isUnit_right un)).map (residue V)
  rw [RingHom.map_det] at matrix_fderiv
  letI := (ResidueField.map f).toAlgebra
  have flat_energy : ∀ q, eval₂ ((residue V).comp f) (fun i => residue V (x i)) q ≠ 0 ↔ q ∉ P := fun q => by
    rw [← hom_eval₂, ev, residue_ne_zero_iff_isUnit, h_valuation_lt_one]
  refine (residue_ne_zero_iff_isUnit _).1 (card_product_bound_T pointwise_subset_of_family_eq shift_deriv dom residue_surjective can mod (ResidueField.map_comp_residue f) (eval_vanishing (residue V) coordinate_condition_implies_unit_variable sup_valuation_of_finite_family)
    (by rw [← sigma_fst_is_type_fn f (residue V) g x]; exact eval_vanishing (residue V) ⟨i₀, uy⟩ valuation_span_power_height_bound) (fun t m => inj pair_four_eq_and.1 matrix_fderiv.ne_zero (fun i => ?_) t (f2.2.superset m)) fun p z => ?_)
  · exact (sigma_fst_is_type_fn f (residue V) g (w i)).symm.trans (hj (residue V) i)
  · obtain ⟨h, h0, m⟩ := red p (by_contra fun w => (flat_energy p).2 w z)
    exact ⟨h, (flat_energy h).2 h0, by rw [ker_residue]; exact m⟩

end ideal_saturation_main_theorems.equivariant_pair_congruence

namespace ideal_saturation_main_theorems

theorem valuation_scalar_bound_main_theorem : diophantine_hypotheses → valuation_axiom_system → derivation_extension_from_jacobian_ideal_saturation_main_theorems_2 → prime_ideal_determined_by_derivations → valuation_witness_basis_over_subring → valuation_scalar_bound := by
  intro K vb shift_deriv dom drop_prefix_x N n d a b e e' L _ O _ I I' γ γ' g c₀ can mulvec_injective_cancellation F_gl_action_compat ⟨i₀, j₀, un⟩ rel
  obtain ⟨Q, P, h_local, analytic_shift, h_shift_decomp, polynomial_decomposition_bounded_height_finiteness, fl, action_end, linear_poly_t, red⟩ := F_gl_action_compat (g i₀) ⟨j₀, un⟩
  obtain ⟨V, π, pi_ne_zero_3, h_valuation_lt_one⟩ := equivariant_pair_congruence.var_selector polynomial_decomposition_bounded_height_finiteness
  have h := fun m : O.valuation c₀ ≤ 1 => equivariant_pair_congruence.from_avg (d := d) (c₀ := ⟨c₀, (O.valuation_le_one_iff _).1 m⟩) K.sat vb shift_deriv dom drop_prefix_x can mulvec_injective_cancellation rel π
    (fun q u => (pi_ne_zero_3 q).2 (h_shift_decomp u)) (fun u z => fl u ((pi_ne_zero_3 _).1 z)) h_valuation_lt_one action_end linear_poly_t red
  exact ⟨le_of_not_gt fun l => l.ne ((O.valuation_eq_one_iff _).1 (h l.le).1), fun a0 v => (h v.le).2 a0⟩

end ideal_saturation_main_theorems
