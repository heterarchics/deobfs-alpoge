import Proofs.valuation_root_of_unity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.dense_subfield_structure_def
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

theorem root_in_subring_closure_with_valuation {O L K : Type} [CommRing O] [IsDomain O] [Field L] [Field K] [Algebra O L] [Algebra O K] [Algebra L K] [IsScalarTower O L K]
    [IsTorsionFree O L] [FiniteDimensional L K] [IsGalois L K] {I : Ideal O} (j : I ≤ Ideal.jacobson ⊥) (b : Basis Gal(K/L) L K)
    (e : ∀ g, b g = g (b 1)) (m : ∀ g h, b g * b h ∈ I • Submodule.span O (Set.range b)) : ∃ W : AddSubgroup (isomorphism_data_affine_map_intertwining K),
      (∀ x, x ∈ W ↔ u x - 1 ∈ Submodule.span O (Set.range b)) ∧ (∀ (g : Gal(K/L)) x y, u y = g (u x) → x ∈ W → y ∈ W) ∧
      ∀ x, (∀ (g : Gal(K/L)) y, u y = g (u x) → y - x ∈ W) → ∃ y c, u y = algebraMap L K c ∧ y - x ∈ W := by
  generalize hΛ : Submodule.span O (Set.range b) = Λ at m
  have main_result_diagonalization_polynomial_relations : ∀ g, b g ∈ Λ := fun g => hΛ.le (Submodule.subset_span ⟨g, rfl⟩)
  have mu : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ I • Λ := Submodule.mul_le.1 (by
    nth_rw 1 2 [← hΛ]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact m g h)
  have noetherian_implies_factorization_opaque : ∀ t : Gal(K/L) → K, (∀ g, t g - 1 ∈ Λ) → Λ ≤ Submodule.span O (Set.range fun g => t g * b g) := fun t h =>
    Submodule.le_of_le_smul_of_le_jacobson_bot (hΛ ▸ Submodule.fg_span (Set.finite_range b)) j (hΛ.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      rw [show b g = t g * b g - (t g - 1) * b g by ring]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩)) (Submodule.mem_sup_right (mu _ (h g) _ (main_result_diagonalization_polynomial_relations g))))))
  refine ⟨{ carrier := {x | u x - 1 ∈ Λ}
            zero_mem' := show (1 : K) - 1 ∈ Λ from (sub_self (1 : K)).symm ▸ zero_mem Λ
            add_mem' := fun {x y} p q => ?_
            neg_mem' := fun {x} p => ?_ }, fun _ => Iff.rfl, fun g x y q p => ?_, fun x h => ?_⟩
  · rw [Set.mem_setOf, unit_val_mul, show u x * u y - 1 = (u x - 1) * (u y - 1) + (u x - 1) + (u y - 1) by ring]
    exact add_mem (add_mem (Submodule.smul_le_right (mu _ p _ q)) p) q
  · obtain ⟨z, q, r⟩ := (Submodule.span_le (p := Λ.map (LinearMap.mulLeft O (u x)))).2
      (by rintro _ ⟨g, rfl⟩; exact ⟨_, main_result_diagonalization_polynomial_relations g, rfl⟩) (noetherian_implies_factorization_opaque _ (fun _ => p) p)
    rw [Set.mem_setOf, ← zero_sub, unit_val_div, div_sub_one (unit_val_ne_zero x), ← neg_sub, show u x - u 0 = u x * z from r.symm, neg_div,
      mul_div_cancel_left₀ _ (unit_val_ne_zero x)]
    exact neg_mem q
  · change u y - 1 ∈ Λ
    rw [q, ← map_one g, ← map_sub]
    exact (Submodule.span_le (p := Λ.comap (g.toLinearMap.restrictScalars O))).2
      (by rintro _ ⟨h, rfl⟩; exact show g (b h) ∈ Λ from ((e (g * h)).trans (congrArg g (e h).symm)) ▸ main_result_diagonalization_polynomial_relations (g * h)) (hΛ.ge p)
  have x0 := unit_val_ne_zero x
  have t : ∀ g : Gal(K/L), g (u x) / u x - 1 ∈ Λ := fun g => (unit_val_div (mk _ ((map_ne_zero g).2 x0)) x) ▸ h g _ rfl
  have le := noetherian_implies_factorization_opaque _ t
  obtain ⟨c, hc⟩ : ∃ c : Basis Gal(K/L) L K, ⇑c = fun g => g (u x) / u x * b g := ⟨_, coe_basisOfTopLeSpanOfCardEqFinrank _
    (b.span_eq.ge.trans (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.span_le_restrictScalars O L _ (le (main_result_diagonalization_polynomial_relations g)))))
    (finrank_eq_card_basis b).symm⟩
  rw [← hc] at le
  have cast_to_complex : ∀ g, u x * c g = g (u x * b 1) := fun g => by rw [hc, map_mul, ← e]; field_simp
  have k : algebraMap L K (c.repr 1 1 * Algebra.trace L K (u x * b 1)) / u x - 1 ∈ Λ := by
    rw [map_mul, trace_eq_sum_automorphisms, ← Finset.sum_congr rfl fun g _ => cast_to_complex g, ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ x0, ← Algebra.smul_def, Finset.smul_sum]
    nth_rw 2 [← c.sum_repr 1]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    obtain ⟨r, q⟩ := (c.mem_span_iff_repr_mem O _).1 (le (t g)) g
    have : g (u x) / u x = ∑ h, c.repr 1 h • c (g * h) := by
      rw [div_eq_iff x0, Finset.sum_mul, ← congrArg g (mul_one (u x)), ← congrArg (fun z => g (u x * z)) (c.sum_repr 1),
        Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [mul_smul_comm, map_smul, smul_mul_assoc, mul_comm (c _), cast_to_complex, cast_to_complex]; rfl
    rw [← sub_smul, show c.repr 1 1 - c.repr 1 g = algebraMap O L r by simp [q, this, Finsupp.single_apply], algebraMap_smul, hc]
    exact Λ.smul_mem r (Set.mem_of_eq_of_mem (by ring) <| add_mem (Submodule.smul_le_right (mu _ (t g) _ (main_result_diagonalization_polynomial_relations g))) (main_result_diagonalization_polynomial_relations g))
  refine ⟨mk _ fun z => b.ne_zero 1 ?_, _, rfl, (congrArg (· - 1 ∈ Λ) (unit_val_div _ x)).mpr k⟩
  rw [z, zero_div] at k
  simpa using noetherian_implies_factorization_opaque _ (fun _ => k) (main_result_diagonalization_polynomial_relations 1)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →+* K) (w : transcendental_witness K) {R : Set (transcendental_witness L)} {k : ℕ}
def lift_zmod_equidistribution_approximation : transcendental_witness L := letI := φ.toAlgebra; w.under (𝓞 L)
omit [NumberField L] [NumberField K] in
def gl_int_to_matrix_R : isomorphism_data_affine_map_intertwining L →+ isomorphism_data_affine_map_intertwining K := (Units.map φ.toMonoidHom).toAdditive
theorem valuation_ramification_index_galois_valuation_ring_structure : ∃ e : ℕ, e ≠ 0 ∧ (∀ x, smul_linear_map w (φ x) = smul_linear_map (lift_zmod_equidistribution_approximation φ w) x ^ e) ∧ ∀ x, prime_exponent_existence w (gl_int_to_matrix_R φ x) = e * prime_exponent_existence (lift_zmod_equidistribution_approximation φ w) x := by
  let _ := φ.toAlgebra
  have : w.asIdeal.LiesOver (lift_zmod_equidistribution_approximation φ w).asIdeal := ⟨rfl⟩
  have k := fun x : L => (valuation_liesOver K (lift_zmod_equidistribution_approximation φ w) w x).symm
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ne_bot _), k, fun x => nonzero_points_card_eq.2 ((k (u x)).trans (by
    rw [show valuation L (lift_zmod_equidistribution_approximation φ w) (u x) = _ from val_eq_real, ← exp_nsmul, nsmul_eq_mul, mul_neg]))⟩
theorem valuation_lt_one_iff_galois_valuation_ring_structure (x : L) : (smul_linear_map w (φ x) < 1 ↔ smul_linear_map (lift_zmod_equidistribution_approximation φ w) x < 1) ∧ (smul_linear_map w (φ x) ≤ 1 ↔ smul_linear_map (lift_zmod_equidistribution_approximation φ w) x ≤ 1) := by
  obtain ⟨e, z, h, -⟩ := valuation_ramification_index_galois_valuation_ring_structure φ w
  rw [h]
  exact ⟨pow_lt_one_iff_of_nonneg zero_le' z, pow_le_one_iff_of_nonneg zero_le' z⟩
theorem valuation_zero_iff_galois_valuation_ring_structure (x : isomorphism_data_affine_map_intertwining L) : prime_exponent_existence w (gl_int_to_matrix_R φ x) = 0 ↔ prime_exponent_existence (lift_zmod_equidistribution_approximation φ w) x = 0 := by
  obtain ⟨e, z, -, h⟩ := valuation_ramification_index_galois_valuation_ring_structure φ w
  rw [h, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.2 z)]
theorem valuation_ring_surjective (v : transcendental_witness L) : ∃ w, lift_zmod_equidistribution_approximation φ w = v := by
  let _ := φ.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, p, q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨Q, p.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext q.over.symm⟩
theorem preimage_finite_set_finite (f : R.Finite) : (lift_zmod_equidistribution_approximation φ ⁻¹' R).Finite := (approximation_existence_galois_valuation_ring_structure f 1 0).elim fun x h =>
  (dvd_map (gl_int_to_matrix_R φ x)).hasFiniteSupport.subset fun w m z => one_ne_zero ((h _ m).1.symm.trans ((valuation_zero_iff_galois_valuation_ring_structure φ w x).1 z))
theorem unit_group_map_preserves_V {x : isomorphism_data_affine_map_intertwining L} (h : x ∈ V R k) : gl_int_to_matrix_R φ x ∈ V (lift_zmod_equidistribution_approximation φ ⁻¹' R) k := fun w m => by
  obtain ⟨e, z, p, -⟩ := valuation_ramification_index_galois_valuation_ring_structure φ w
  rw [show u (gl_int_to_matrix_R φ x) - 1 = φ (u x - 1) by rw [map_sub, map_one]; rfl, p]
  exact (pow_le_of_le_one zero_le' ((h _ m).le.trans (exists_weight_one k)) z).trans_lt (h _ m)
def compatible_lift_data : Prop := (∀ x, smul_linear_map w (φ x) = smul_linear_map (lift_zmod_equidistribution_approximation φ w) x) ∧ ∀ x, prime_exponent_existence w (gl_int_to_matrix_R φ x) = prime_exponent_existence (lift_zmod_equidistribution_approximation φ w) x
variable {φ w} in
theorem unit_valuation_one_implies_isometry {x : isomorphism_data_affine_map_intertwining L} (h : prime_exponent_existence w (gl_int_to_matrix_R φ x) = 1) : compatible_lift_data φ w := by
  obtain ⟨e, -, p, q⟩ := valuation_ramification_index_galois_valuation_ring_structure φ w
  obtain rfl : e = 1 := Int.natCast_dvd_natCast.1 ⟨_, h.symm.trans (q x)⟩ |> Nat.dvd_one.1
  exact ⟨fun x => (p x).trans (pow_one _), fun x => (q x).trans (one_mul _)⟩
theorem submatrix_2 (f : R.Finite) {ι : Type} [Finite ι] (c : ι → L) : ∃ ρ : L, ρ ≠ 0 ∧ ∀ v ∈ R, smul_linear_map v ρ < 1 ∧ ∀ i, smul_linear_map v (ρ * c i) ≤ 1 := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) c
  obtain ⟨x, h⟩ := approximation_existence_galois_valuation_ring_structure f 1 0
  refine ⟨u x * ring_int_embedding d.1, mul_ne_zero (unit_val_ne_zero x) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2), fun v m => ?_⟩
  have : smul_linear_map v (u x) < 1 := (nonzero_points_card_eq.1 (h v m).1).trans_lt (exp_lt_exp.2 (show (-1 : ℤ) < 0 by omega))
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' (gl_inverse_right_action _)).trans_lt this, fun i => (e i).elim fun r q => ?_⟩
  rw [mul_assoc, ← q.trans (Algebra.smul_def _ _), map_mul]
  exact mul_le_one' this.le (gl_inverse_right_action r)

variable [Algebra L K] (g : Gal(K/L))
variable (L) in
abbrev bounded_of_succ : transcendental_witness K → transcendental_witness L := lift_zmod_equidistribution_approximation (algebraMap L K)
variable (K) in
abbrev up : isomorphism_data_affine_map_intertwining L →+ isomorphism_data_affine_map_intertwining K := gl_int_to_matrix_R (algebraMap L K)
abbrev commutation_with : isomorphism_data_affine_map_intertwining K →+ isomorphism_data_affine_map_intertwining K := gl_int_to_matrix_R (g : K →+* K)
abbrev real_span_lie : transcendental_witness K → transcendental_witness K := lift_zmod_equidistribution_approximation (g : K →+* K)
variable (L) in
def trace_JAJA : isomorphism_data_affine_map_intertwining K →+ isomorphism_data_affine_map_intertwining L := (Units.map (Algebra.norm L)).toAdditive
theorem gal_action_preserves_valuation_property : compatible_lift_data (g : K →+* K) w := (approximation_existence_galois_valuation_ring_structure (Set.finite_singleton w) 1 0).elim fun x h =>
  unit_valuation_one_implies_isometry (x := commutation_with g⁻¹ x) ((congrArg (prime_exponent_existence w) (unit_val_injective (g.apply_symm_apply _))).trans (h w rfl).1)
theorem norm_invariant_under_gal_action : bounded_of_succ L (real_span_lie g w) = bounded_of_succ L w := congrArg (lift_zmod_equidistribution_approximation · w) g.toAlgHom.comp_algebraMap
theorem gal_action_mul_composition_galois_valuation_ring_structure (h : Gal(K/L)) : real_span_lie (g * h) w = real_span_lie h (real_span_lie g w) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem gal_action_identity_galois_valuation_ring_structure : real_span_lie (1 : Gal(K/L)) w = w := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
variable (L K) in
omit [NumberField L] [NumberField K] in
def t_pow_r_eq : Gal(K/L) →* AddMonoid.End (isomorphism_data_affine_map_intertwining K) :=
  ⟨⟨fun g => commutation_with g, AddMonoidHom.ext fun _ => unit_val_injective rfl⟩, fun _ _ => AddMonoidHom.ext fun _ => unit_val_injective rfl⟩
theorem gal_preserves_valuation_set_V {y : isomorphism_data_affine_map_intertwining K} (h : y ∈ V (bounded_of_succ L ⁻¹' R) k) : commutation_with g y ∈ V (bounded_of_succ L ⁻¹' R) k :=
  special_element_data (fun w m => show bounded_of_succ L (real_span_lie g w) ∈ R from (norm_invariant_under_gal_action w g).symm ▸ m) le_rfl (unit_group_map_preserves_V _ h)
theorem gal_preserves_valuation_set_U {y : isomorphism_data_affine_map_intertwining K} (h : y ∈ U (bounded_of_succ L ⁻¹' R)) : commutation_with g y ∈ U (bounded_of_succ L ⁻¹' R) := fun w m =>
  ((gal_action_preserves_valuation_property w g).2 y).trans (h _ (show bounded_of_succ L (real_span_lie g w) ∈ R from (norm_invariant_under_gal_action w g).symm ▸ m))
variable [IsGalois L K]
theorem trace_of_norm_expansion (y : isomorphism_data_affine_map_intertwining K) : up K (trace_JAJA L y) = ∑ g : Gal(K/L), commutation_with g y := unit_val_injective ((Algebra.norm_eq_prod_automorphisms L (u y)).trans
  ((congrArg Units.val (toMul_sum _ fun g => commutation_with g y)).trans (Units.coe_prod _ _)).symm)
theorem valuation_of_trace_expansion (y : isomorphism_data_affine_map_intertwining K) : prime_exponent_existence w (up K (trace_JAJA L y)) = ∑ g : Gal(K/L), prime_exponent_existence (real_span_lie g w) y := by
  rw [trace_of_norm_expansion, map_sum]; exact Finset.sum_congr rfl fun g _ => (gal_action_preserves_valuation_property w g).2 y
theorem box_sum_over_finite_set (v : transcendental_witness K) : ∃ y : isomorphism_data_affine_map_intertwining K, ∀ w, bounded_of_succ L w = bounded_of_succ L v → prime_exponent_existence w (up K (trace_JAJA L y)) = ∑ g : Gal(K/L), if real_span_lie g w = v then 1 else 0 :=
  (approximation_existence_galois_valuation_ring_structure (preimage_finite_set_finite _ (Set.finite_singleton (bounded_of_succ L v))) (fun w => if w = v then 1 else 0) 0).imp fun y h w e =>
    (valuation_of_trace_expansion w y).trans (Finset.sum_congr rfl fun g _ => (h _ ((norm_invariant_under_gal_action w g).trans e)).1)
variable {w} in
theorem hensel_lemma_holds {v : transcendental_witness K} (e : bounded_of_succ L w = bounded_of_succ L v) : ∃ g : Gal(K/L), real_span_lie g w = v := by_contra fun n => (box_sum_over_finite_set (L := L) v).elim fun y h => by
  have := (valuation_zero_iff_galois_valuation_ring_structure _ v _).2 ((congrArg (prime_exponent_existence · (trace_JAJA L y)) e).symm.trans
    ((valuation_zero_iff_galois_valuation_ring_structure _ w _).1 ((h w e).trans (Finset.sum_eq_zero fun g _ => if_neg fun z => n ⟨g, z⟩))))
  rw [h v rfl, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact one_ne_zero ((if_pos rfl).symm.trans (this 1 (Finset.mem_univ _)))
variable (K) in
theorem unit_avoidance_subset (f : R.Finite) : ∃ (W : AddSubgroup (isomorphism_data_affine_map_intertwining K)) (k : ℕ), V (bounded_of_succ L ⁻¹' R) k ≤ W ∧ (∀ g : Gal(K/L), ∀ x ∈ W, commutation_with g x ∈ W) ∧
    (∀ x, (∀ g : Gal(K/L), commutation_with g x - x ∈ W) → ∃ c : isomorphism_data_affine_map_intertwining L, up K c - x ∈ W) ∧ W ≤ U (bounded_of_succ L ⁻¹' R) := by
  obtain rfl | ⟨v₀, m₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨⊤, 0, le_top, fun _ _ _ => trivial, fun _ _ => ⟨0, trivial⟩, fun _ _ _ => False.elim⟩
  obtain ⟨O, hO⟩ : ∃ O : Subring L, ∀ x, x ∈ O ↔ ∀ v ∈ R, smul_linear_map v x ≤ 1 := ⟨⨅ v ∈ R, (smul_linear_map v).integer, fun x => by
    simp only [Subring.mem_iInf]; rfl⟩
  let n := IsGalois.normalBasis L K
  obtain ⟨ρ, z, h⟩ := submatrix_2 f fun p : Gal(K/L) × Gal(K/L) × Gal(K/L) => n.repr (n p.1 * n p.2.1) p.2.2
  let r : O := ⟨ρ, (hO ρ).2 fun v m => (h v m).1.le⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis Gal(K/L) L K, ∀ g, b g = (ρ * ρ) • n g :=
    ⟨n.isUnitSMul fun _ => (mul_ne_zero z z).isUnit, n.isUnitSMul_apply _⟩
  have mm : ∀ g i, b g * b i ∈ Ideal.span {r} • Submodule.span O (Set.range b) := fun g i => by
      rw [show b g * b i = r • ∑ p, (⟨_, (hO _).2 fun v m => (h v m).2 (g, i, p)⟩ : O) • b p by
        rw [hb, hb, smul_mul_smul_comm, ← n.sum_repr (n g * n i), Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [hb, Subring.smul_def, smul_smul, r, n.sum_repr]; congr 1; ring]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
        (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := root_in_subring_closure_with_valuation (I := Ideal.span {r}) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => by
    have o : ∀ v ∈ R, smul_linear_map v (ρ * y + 1) = 1 := fun v m => v_invariant_under_proj _ (by
      rw [add_sub_cancel_right, map_mul]; exact (mul_le_of_le_one_right' ((hO _).1 y.2 v m)).trans_lt (h v m).1)
    exact IsUnit.of_mul_eq_one ⟨(ρ * y + 1)⁻¹, (hO _).2 fun v m => by rw [map_inv₀, o v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀
      ((Valuation.ne_zero_iff _).1 ((o v₀ m₀).trans_ne one_ne_zero)))))) b
    (fun g => by rw [hb, hb, Algebra.smul_def, Algebra.smul_def, map_mul g, g.commutes, ← IsGalois.normalBasis_apply]) mm
  obtain ⟨τ, z', h'⟩ := submatrix_2 (preimage_finite_set_finite (algebraMap L K) f) b.traceDual
  obtain ⟨k, hk⟩ := exp_lower_bound_H (preimage_finite_set_finite (algebraMap L K) f) fun w => valuation_of_nonzero_ne_zero (v := w) z'
  refine ⟨W, k, fun x p => (w_of_EE_identity x).2 ((b.mem_span_iff_repr_mem O _).2 fun i => ⟨⟨b.repr (u x - 1) i, (hO _).2 fun v m => ?_⟩, rfl⟩),
    fun g x => w_of_WEx_identity g x _ rfl, fun x p => ?_, fun x p w m => ?_⟩
  · obtain ⟨w, rfl⟩ := valuation_ring_surjective (algebraMap L K) v
    rw [← (valuation_lt_one_iff_galois_valuation_ring_structure _ w _).2, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_automorphisms]
    refine Valuation.map_sum_le _ fun g _ => (((gal_action_preserves_valuation_property w g).1 _).trans (map_mul _ _ _)).trans_le ?_
    have q : bounded_of_succ L (real_span_lie g w) ∈ R := (norm_invariant_under_gal_action w g).symm ▸ m
    exact (mul_le_mul' ((p _ q).le.trans (hk _ q)) le_rfl).trans ((map_mul _ _ _).ge.trans ((h' _ q).2 i))
  · obtain ⟨y, c, e, q⟩ := W_cubed_zero x fun g y e => unit_val_injective (y := commutation_with g x) e ▸ p g
    exact ⟨mk c fun z => unit_val_ne_zero y (by rw [e, z, map_zero]), (congrArg (· - x ∈ W) (unit_val_injective (x := y) (y := up K (mk c _)) e)).mp q⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => smul_linear_map w (b g)
  have matrix_right_inverse : ∀ z ∈ Submodule.span O (Set.range b), smul_linear_map w z ≤ smul_linear_map w (b g) := fun z q => by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun i e => e ▸ hg i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
    | smul a z _ q =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((valuation_lt_one_iff_galois_valuation_ring_structure (algebraMap L K) w a.1).2.2 ((hO _).1 a.2 _ m))).trans q
  have matrix_left_inverse : ∀ y ∈ W, -prime_exponent_existence w y ≤ 0 := fun y q => exp_le_exp.1 (val_eq_real.ge.trans (by
    rw [← sub_add_cancel (u y) 1]
    exact Valuation.map_add_le _ ((matrix_right_inverse _ ((w_of_EE_identity y).1 q)).trans ((mul_le_iff_le_one_right (zero_lt_iff.2 (valuation_of_nonzero_ne_zero (b.ne_zero g)))).1
      ((map_mul _ _ _).ge.trans (matrix_right_inverse _ (Submodule.smul_le_right (mm g g)))))) (map_one _).le))
  have := matrix_left_inverse _ (neg_mem p)
  rw [map_neg] at this
  linarith [matrix_left_inverse x p]

end almost_complex_lattice_automorphic.dense_subfield_structure_def
