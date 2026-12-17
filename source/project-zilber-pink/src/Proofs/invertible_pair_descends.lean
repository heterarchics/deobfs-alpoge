import Proofs.weighted_nilpotent_decomposition
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {g g' s s' : sq_matrix n R} {w w' : integer_vector_equiv l}

theorem ring_hom_commutes_commutator {R' : Type} [CommRing R'] (φ : R →+* R') (g : sq_matrix n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, ad_single_basis_image, ad_single_basis_image]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem map_preserves_algebraic_group_decomposition_4 {R' : Type} [CommRing R'] (φ : R →+* R') (h : parabolic_automorphism_structure H.L g) : parabolic_automorphism_structure H.L (φ.mapMatrix g) :=
  of_commute_condition fun i => sub_eq_zero.1 (by rw [← ring_hom_commutes_commutator, h, sub_self, map_zero])
theorem map_preserves_algebraic_group_decomposition_5 {R' : Type} [CommRing R'] (φ : R →+* R') (h : spanning_communicator_condition H w g) : spanning_communicator_condition H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure sub_equiv_inductive (w : integer_vector_equiv l) (g g' : sq_matrix n R) : Prop where
  inv : g * g' = 1
  hm : parabolic_automorphism_structure H.L g
  mon : spanning_communicator_condition H w g
  p_adic_norm_formula : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem sub_equiv_inductive.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : sub_equiv_inductive H w g g') : sub_equiv_inductive H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], map_preserves_algebraic_group_decomposition_4 φ h.hm, map_preserves_algebraic_group_decomposition_5 φ h.mon, fun a b k p q => by simp [h.p_adic_norm_formula a b k p q]⟩
theorem sub_equiv_inductive.preimage_2 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, sub_equiv_inductive H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : sub_equiv_inductive H w g g' :=
  have k : ∀ {M N : sq_matrix n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], of_commute_condition fun j => k fun i => by rw [ring_hom_commutes_commutator, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).p_adic_norm_formula a b k p q)⟩
theorem sub_equiv_inductive.is_lift_unique (δ : graded_hopf_algebra_structure H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : sub_equiv_inductive H w g g') (h' : sub_equiv_inductive H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := differential_order.mem_torus_iff_diagonal.1 (δ.tor (A := ⊤) ((h.hm.action_preserves_membership h.inv).mul h'.hm) (differential_order.product_of_inverses (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.coprimality_of_Z_up (h.mon.action_preserves_membership h.inv)) fun _ => trivial)
  replace e : s = g * differential_order.diagonal_torus_element_root_group_frobenius H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.constant_direction_field.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.p_adic_norm_formula a b k hb ha
    rwa [e, differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, h.p_adic_norm_formula a b k hb ha, one_mul, hb, differential_order.prod_pow_units_single] at this)
  rw [differential_order.diagonal_one_root_group_frobenius, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def diagonalizable_ad (w : integer_vector_equiv l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.weight_symmetry_finite (σ : Std H) : {w | diagonalizable_ad H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : integer_vector_equiv l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.weight_function_extensionality_algebraic_group_decomposition (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.ad_double_root_element (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, transcendence_setup_transcendence_approximation_main H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : diagonalizable_ad H w := by
  have r := differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) σ
  have p : ∀ k, transcendence_setup_transcendence_approximation_main H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : integer_vector_equiv l}, (∀ v, transcendence_setup_transcendence_approximation_main H 1 ⊤ v → transcendence_setup_transcendence_approximation_main H 1 ⊤ (w v)) → ∀ v, transcendence_setup_transcendence_approximation_main H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, transcendence_setup_transcendence_approximation_main H 1 ⊤ v → transcendence_setup_transcendence_approximation_main H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.three_way_shifted_sum r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.spectrum_ncard)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, transcendence_setup_transcendence_approximation_main H 1 ⊤ v → transcendence_setup_transcendence_approximation_main H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.three_way_shifted_sum r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.spectrum_ncard)).resolve_right fun c => a.no_opposite_pair (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem weight_surjectivity_from_inverse [Nontrivial R] (h : spanning_communicator_condition H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (differential_order.invertible_matrix_nonzero_column e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem unit_separated_ring.unit_action_on_F {k : Type} [Field k] {g g' : sq_matrix n k} (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k) (μ : isomorphism_data_affine_map_intertwining H k) (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) :
    ∃ w, diagonalizable_ad H w ∧ ∃ s s', sub_equiv_inductive H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.existence_of_decomposition_in_double_coset (Λ := ⊤) μ (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) hm e (fun _ _ _ a => (a trivial).elim)
    (stabilizer_char.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := γ.constant_direction_field.exists_nonneg_weight_vector ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.linear_map_lift_to_group_element one_le_I_one
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := γ.G_has_inverses (mem_G_of_mem_G_prime u1)
  obtain ⟨r, -, r2, -⟩ := γ.G_has_inverses (mul_mem (mem_G_of_mem_G_prime v1) s1)
  have h1 := h.mul s2
  have e1 := differential_order.product_of_inverses (differential_order.product_of_inverses triple_product_of_t_minus_one_is_zero e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.constant_direction_field.base.1
  choose a ha using fun j => differential_order.invertible_matrix_nonzero_column e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (mem_G_of_mem_G_prime v1) s1) (torus_in_group_G (differential_order.diagonal_in_full_torus z))
  obtain ⟨t, t2, sum_bounded_by_next_growth, -⟩ := γ.G_has_inverses t1
  have h2 : spanning_communicator_condition H (w'.trans w) _ := h1.mul (differential_order.torus_weight_shifted_refl (differential_order.diagonal_in_full_torus z))
  have e2 := differential_order.product_of_inverses (differential_order.product_of_inverses triple_product_of_t_minus_one_is_zero e) sum_bounded_by_next_growth
  have double_poly_map := ((γ.group_G_le_weight_submonoid (mem_G_of_mem_G_prime u1)).1.mul hm).mul (γ.group_G_le_weight_submonoid t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 double_poly_map
  have c0_prime_bound := weight_surjectivity_from_inverse (h2.action_preserves_membership e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.constant_direction_field.ad_double_root_element (weight_surjectivity_from_inverse h1 e1) c0_prime_bound fun y p => (one_le_two_pow_nat y p).trans_eq ?_, _, _, ⟨e2, double_poly_map, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have ring_int_embedding : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) ring_int_embedding
    obtain rfl : a c = i := by_contra fun f => ha c (h1.vec_single_of_vanishing ring_int_embedding q _ f)
    rw [differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, p, differential_order.prod_pow_units_single, hz]
  · have := mul_mem (conjugation_preserves_weighted_group δ (double_poly_map.action_preserves_membership e2) (mul_eq_one_comm.1 e2) (h2.action_preserves_membership e2) c0_prime_bound (fun _ _ => AddSubgroup.mem_top _) double_submodule_via_product) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), sum_bounded_by_next_growth, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 triple_product_of_t_minus_one_is_zero,
      one_mul] at this

open TensorProduct in
theorem Std.etale_separation_existence (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : sq_matrix n K} (s : sub_equiv_inductive H w t t') :
    ∃ g g' : sq_matrix n ℚ, sub_equiv_inductive H w g g' := by
  obtain ⟨c, hc⟩ := differential_order.graded_hopp_exists_for_large_factorial σ
  obtain ⟨e1, e2⟩ := sub_equiv_inductive.is_lift_unique ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, sub_equiv_inductive.preimage_2 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.cone_element_scaling_dichotomy (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : sq_matrix n k, sub_equiv_inductive H w g g') : ∃ g g' : sq_matrix n ℚ, sub_equiv_inductive H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (is_unit_mod_p_adic (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.etale_separation_existence hw ((sub_equiv_inductive.preimage_2 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def scaled_matrix (r : R) (δ : sq_matrix n ℤ) : sq_matrix n R := r • δ.map (Int.cast : ℤ → R)
theorem map_matrix_commutes_with_scaling {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : sq_matrix n ℤ) : φ.mapMatrix (scaled_matrix r δ) = scaled_matrix (φ r) δ := by
  ext; simp [scaled_matrix]
theorem sub_equiv_inductive.lift_to_QD {N : ℤ} {δ δ' : sq_matrix n ℤ} (triangular_action_conditions : N ≠ 0) (h : sub_equiv_inductive H w (scaled_matrix (N : ℚ)⁻¹ δ) (scaled_matrix (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    sub_equiv_inductive H w (scaled_matrix r δ) (scaled_matrix r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 triangular_action_conditions : (N : ℚ) ≠ 0))
  rw [← map_matrix_commutes_with_scaling, ← map_matrix_commutes_with_scaling]
  refine (sub_equiv_inductive.preimage_2 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [map_matrix_commutes_with_scaling, map_matrix_commutes_with_scaling, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.linear_form_in_ideal (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : sq_matrix n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : sq_matrix n k, sub_equiv_inductive H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → sub_equiv_inductive H w (scaled_matrix r δ) (scaled_matrix r δ') := by
  by_cases h : ∃ g g' : sq_matrix n ℚ, sub_equiv_inductive H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : sq_matrix n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, scaled_matrix ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.lift_to_QD (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.cone_element_scaling_dichotomy hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem eventual_algebraicity_holds : structural_axioms := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.parameterized_level_map
  obtain ⟨c2, h2⟩ := factorial_invertibility_implies_unit_weights (H := H)
  have := σ.weight_symmetry_finite.to_subtype
  choose abs_le_one_cases D D' hD using fun w : {w | diagonalizable_ad H w} => σ.linear_form_in_ideal w.2.1
  obtain ⟨main_result_step_three, h4⟩ := Finite.exists_le abs_le_one_cases
  obtain ⟨c, e1, e2, g_inverse_lipschitz⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, abs_le_one_cases w ≤ c := ⟨c1 + c2 + main_result_step_three, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | diagonalizable_ad H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : sq_matrix n k, sub_equiv_inductive H w.1 g g'}).image fun w => D w c (g_inverse_lipschitz w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (g_inverse_lipschitz w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [scaled_matrix, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : sq_matrix n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = scaled_matrix r d * k := fun d k => by
    rw [scaled_matrix, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, K_equals_G_when_two_is_unit γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (g_inverse_lipschitz w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.G_is_in_domain b).1, s.hm.mul (γ.G_is_in_domain b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w_of_EE_identity, s, s', s1, s2⟩ := (γ.map φ).unit_action_on_F (δ.map φ) (h2 c e2 _ u) (map_preserves_algebraic_group_decomposition_4 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w_of_EE_identity⟩ c (g_inverse_lipschitz _) ⟨_, _, u, _, _, s1⟩ R r hr
  have matrix_right_inverse := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.action_preserves_membership t.inv).mul h.2) (differential_order.product_of_inverses (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (sub_equiv_inductive.is_lift_unique (δ.map φ) w_of_EE_identity.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w_of_EE_identity⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, matrix_right_inverse, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', bound_iterated, k_leq_R_bound, -⟩ := γ.G_has_inverses b
  have matrix_left_inverse := mul_mem matrix_right_inverse bound_iterated
  rw [mul_assoc, mul_assoc, k_leq_R_bound, mul_one] at matrix_left_inverse
  have unit_shift_lemma := (γ.map φ).valuation_membership_property_algebraic_group_decomposition (δ.map φ) (map_matrix_preserves_group φ γ.two matrix_left_inverse) (map_preserves_algebraic_group_decomposition_5 φ ((t.mon.action_preserves_membership t.inv).mul (hD _ c (g_inverse_lipschitz _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.omega_trivial_if_preserves_predicate (differential_order.all_ones_satisfies_weight_condition σ) unit_shift_lemma fun z p =>
    ⟨(σ.submonoid_element_properties unit_shift_lemma).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w_of_EE_identity.2.2 _)))⟩) y)
  rfl

end almost_complex_lattice_automorphic.algebraic_group_decomposition
