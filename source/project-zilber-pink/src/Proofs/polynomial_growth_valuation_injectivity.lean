import Proofs.integral_denominator_clearing
import Proofs.galois_vanishing_ratios

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H.countability_and_automorphisms almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {τ K F : Type} [Field K] [Field F] {A : Subring K}

theorem polynomial_growth_power {f : ℕ → ℕ} (k : ℕ) (h : polynomial_height_bounds_2.rho_structure f) : polynomial_height_bounds_2.rho_structure fun X => f X ^ k := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.rho_structure.pow k h
theorem ring_hom_preserves_polynomial_root (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) {p : Polynomial (MvPolynomial τ ℤ)}
    (e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 w) a = 0) : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun i => val φ (w i)) (val φ a) = 0 := by
  have m : ∀ k, eval_ring_hom_transcendence_valuation_bounds_3 w (p.coeff k) ∈ A := fun k => aeval_in_subfield A hw _
  rw [← val_phi_zero φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, val_phi_finset_sum φ _ fun k _ => mul_mem (m k) (pow_mem ha k)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [val_map_mul φ (m k) (pow_mem ha k), val_map_pow φ ha]; exact congrArg (· * _) (val_phi_aeval φ hw _).symm
theorem ring_hom_preserves_integral_dependence (φ : A →+* F) {w : τ → K} (hw : ∀ i, w i ∈ A) {a : K} (ha : a ∈ A) (h : a ∈ over_element_in_subring w) :
    val φ a ∈ over_element_in_subring fun i => val φ (w i) :=
  let ⟨p, m, e⟩ := mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 h
  mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨p, m, ring_hom_preserves_polynomial_root φ hw ha e⟩
theorem val_composition {F' : Type} [Field F'] (φ : A →+* F) (s : F →+* F') (a : K) : val (s.comp φ) a = s (val φ a) := by
  unfold val; split_ifs <;> simp
theorem divisor_valuation_is_unit {O : ValuationSubring K} {a N : ℕ} (d : a ∣ N) (h : O.valuation (N : K) = 1) : O.valuation (a : K) = 1 := by
  obtain ⟨b, rfl⟩ := d
  have := fun n : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O n)
  rw [Nat.cast_mul, map_mul] at h
  exact (this a).antisymm (h.ge.trans (mul_le_of_le_one_right' (this b)))
theorem product_bound_by_power_valuation_injectivity_ring_hom {ι : Type*} [Fintype ι] {N : ι → ℕ} {Y : ℕ} (h : ∀ i, N i ≤ 2 ^ Y) : ∏ i, N i ≤ 2 ^ (Fintype.card ι * Y) := by
  rw [pow_mul']; exact Finset.prod_le_pow_card _ _ _ fun i _ => h i
theorem multiset_product_of_family {ι : Type*} [Finite ι] {α : ℕ → Type} {P : ι → ∀ Y, α Y → ℕ → Prop}
    (h : ∀ i, ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ P i Y a N) :
    ∃ c, ∀ Y a, 2 ≤ Y → ∃ N, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ i, ∃ N', N' ∣ N ∧ P i Y a N' := by
  have := Fintype.ofFinite ι
  choose c h using h
  obtain ⟨e, he⟩ := (polynomial_height_bounds_2.rho_structure.const (Fintype.card ι)).mul (polynomial_growth_power (Finset.univ.sup c) polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth)
  refine ⟨e, fun Y a hY => ?_⟩
  choose N n0 n1 shift_two using fun i => h i Y a hY
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => n0 i, up_integer_matrix_bound (product_bound_by_power_valuation_injectivity_ring_hom fun i => up_integer_matrix_bound (n1 i) (Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (Finset.mem_univ i)))) (he Y hY), fun i => ⟨_, Finset.dvd_prod_of_mem N (Finset.mem_univ i), shift_two i⟩⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m l Y : ℕ} {c₀ : Fin (C.r 3)} {p x : vec_2 D.n ℝ}
abbrev root_of_unity_or_theta (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (c₀ : Fin (C.r 3)) (x : vec_2 D.n ℝ) (o : Option (Fin (C.r 3))) : ℂ := o.elim ζ (proportional_entries_from (C.θ 3) c₀ x)
theorem ring_hom_commutes_aeval_valuation_injectivity_ring_hom (j : K →+* F) (w : τ → K) (f : MvPolynomial τ ℤ) : j (aeval w f) = aeval (fun i => j (w i)) f :=
  RingHom.congr_fun (ringHom_ext' (f := j.comp (eval_ring_hom_transcendence_valuation_bounds_3 w)) (g := eval_ring_hom_transcendence_valuation_bounds_3 fun i => j (w i)) (RingHom.ext_int _ _) fun i => by simp [eval_ring_hom_transcendence_valuation_bounds_3]) f
theorem spec (hm : h_linear_dependence_transfer) (hz : is_admissible_algebraic_number C ζ) (Λ : AuxiliaryDataStructure C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0)
    (j : K →+* ℂ) {ξ : _ → K} {V : _ → K} (h1 : ∀ o, j (ξ o) = root_of_unity_or_theta C ζ c₀ p o) (h2 : ∀ a, j (V a) = Λ.U c₀ p a) (φ : A →+* ℂ) (m1 : ∀ o, ξ o ∈ A)
    (double_poly_map : ∀ a, V a ∈ A) (h : ∀ o, val φ (ξ o) = root_of_unity_or_theta C ζ c₀ x o) : ∃ g, ∀ a, val φ (V a) = Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ x) a := by
  refine (hm D C ζ hz m l Y Λ c₀ p hp x hx (fun a => val φ (V a)) p0 x0 fun f e => ?_).imp fun g => congrFun
  have z : aeval (Sum.elim ξ V) f = 0 := j.injective (by
    rw [ring_hom_commutes_aeval_valuation_injectivity_ring_hom, map_zero, ← e]; congr 2; funext i; cases i <;> simp [h1, h2])
  rw [← val_phi_zero φ, ← z, val_phi_aeval φ (Sum.forall.2 ⟨m1, double_poly_map⟩)]
  congr 2; funext i; cases i <;> simp [h]
theorem algebraically_closed_root_existence [IsAlgClosed K] (Λ : AuxiliaryDataStructure C ζ m l Y) (hp : p ∈ D.X) (p0 : C.θ 3 p c₀ ≠ 0) (j : K →+* ℂ) {u : _ → K}
    (h1 : ∀ c, j (u c) = proportional_entries_from (C.θ 3) c₀ p c) : ∃ (q : _) (V : _ → K), monic_bounded_coeff_condition q Y ∧ ∀ a, j (V a) = Λ.U c₀ p a ∧ q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) (V a) = 0 := by
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := Λ.small c₀
  have e : j.comp (eval_ring_hom_transcendence_valuation_bounds_3 u) = eval_ring_hom_transcendence_valuation_bounds_3 (proportional_entries_from (C.θ 3) c₀ p) := ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_ring_hom_transcendence_valuation_bounds_3, h1]
  choose V hV using fun a => (IsAlgClosed.splits (q.map (eval_ring_hom_transcendence_valuation_bounds_3 u))).mem_range_of_isRoot (q_bracket_bound.1.map _).ne_zero (i := j)
    (x := Λ.U c₀ p a) (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, e]; exact pm_identity p hp p0 a)
  exact ⟨q, V, q_bracket_bound, fun a => ⟨hV a, j.injective (by rw [Polynomial.hom_eval₂, e, hV, map_zero]; exact pm_identity p hp p0 a)⟩⟩
theorem U_injective_in_second_arg (Λ : AuxiliaryDataStructure C ζ m l Y) (hx : x ∈ D.X) (x0 : C.θ 3 x c₀ ≠ 0) {ω ω'} (h : ∀ a, Λ.U c₀ x (a, ω) = Λ.U c₀ x (a, ω')) : ω = ω' :=
  Λ.sep x hx _ _ fun a => (div_left_inj' (pow_ne_zero _ x0)).1 (h a)

theorem uniform_valuation_injectivity (hm : h_linear_dependence_transfer) (rational_theta_series : growth_bound_analytic_matrix_symplectic) (hz : is_admissible_algebraic_number C ζ) (m : ℕ) (G : isomorphism_data_affine_map_intertwining (Option (Option (Fin (C.r 3))))) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = root_of_unity_or_theta C ζ c₀ x o) : ∃ c : ℕ, ∀ Y (Λ : Σ l, AuxiliaryDataStructure C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : integral_closure_with_rationals G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = root_of_unity_or_theta C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← ring_hom_commutes_aeval_valuation_injectivity_ring_hom, e, map_zero]
  obtain ⟨q, c1, hq, eq⟩ := exists_b_matching_v fun c => G.int (some (some c))
  obtain ⟨c2, rational_theta_series⟩ := rational_theta_series G.n
  have y := (polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth.add (polynomial_height_bounds_2.rho_structure.const c1)).add (polynomial_height_bounds_2.rho_structure.const G.M)
  obtain ⟨e, he⟩ := (polynomial_height_bounds_2.rho_structure.const G.M).add ((polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth.mul polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth).mul (polynomial_growth_power c2 (((polynomial_height_bounds_2.rho_structure.const (m + 2)).add
    ((property_preserved_under_composition_polynomial_height_bounds_8 (property_preserved_under_composition_polynomial_height_bounds_8 y)).add (polynomial_height_bounds_2.rho_structure.const 1))).add (polynomial_growth_power m (polynomial_growth_power 2 (polynomial_height_bounds_2.rho_structure.mul (polynomial_growth_power (Fintype.card (Fin (C.r 3)))
      ((polynomial_height_bounds_2.rho_structure.const (G.n ^ G.n)).mul y)) y))))))
  refine ⟨e, fun Y ⟨l, Λ⟩ hY => ?_⟩
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := algebraically_closed_root_existence Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := two_polynomial_root_structure G.bas (Y := Y + c1 + G.M) (bound_monotonicity_diophantine_approximation_valuation_3 hq' (by omega)) (bound_monotonicity_diophantine_approximation_valuation_3 hq (by omega)) G.pos
    (up_integer_matrix_bound Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(lattice_reindexing_linear_maps.projection_2 i).mono (by omega) (one_le_pow_two _), mem_adjoin_range_T _ i⟩) eq
  dsimp only at he
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ scaling_factor_existence Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have p_adic_val : ∀ a, V a ∈ integral_closure_with_rationals G.x := fun a => torsion_free_integral_domain (pow_pos G.pos (scaling_factor_existence Y')) (subset_transcendence_valuation_bounds (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : integral_closure_with_rationals G.x →+* ℂ) a b, val φ (G.M ^ scaling_factor_existence Y' * (V a - V b)) = G.M ^ scaling_factor_existence Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [val_map_mul φ (pow_mem (natCast_mem _ _) _) (sub_mem (p_adic_val a) (p_adic_val b)), val_map_pow φ (natCast_mem _ _), val_phi_nat_cast,
      val_map_sub φ (p_adic_val a) (p_adic_val b)]
  have sp := fun x a b => spec (x := x) (A := integral_closure_with_rationals G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (scaling_factor_existence (scaling_factor_existence Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (over_element_in_subring G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ scaling_factor_existence Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : over_element_in_subring G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (rational_theta_series G.K G.x (Fin m) (fun a => G.M ^ scaling_factor_existence Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => height_monotone_in_index ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((adjoin_finite_rank_bound_integral_closure_denominator_clearing G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have nat_literal_bound : ∀ (φ : integral_closure_with_rationals G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← val_phi_aeval φ G.val_in_ring_of_int, e, val_phi_zero]
    obtain ⟨s, hs⟩ := conjugate_root_automorphism_integral_closure_denominator_clearing hz.1 (b := val φ (G.ξ (some none))) (by
      have := nat_literal_bound φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [ring_hom_commutes_aeval_valuation_injectivity_ring_hom, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_composition φ s.toRingHom _).trans hs) (nat_literal_bound _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.val_in_ring_of_int _) p_adic_val c
    by_contra! z
    refine ne (g.1.injective (U_injective_in_second_arg Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_composition, val_composition, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 shift_two using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), up_integer_matrix_bound (product_of_powers_of_two_bound Nat.lt_two_pow_self.le (product_bound_by_power_valuation_injectivity_ring_hom n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.val_in_ring_of_int _) p_adic_val c
  have q_map_matrix_ring_hom := divisor_valuation_is_unit (dvd_mul_right _ _) u
  have h_aeval_in_o : ∀ y : over_element_in_subring G.x, val φ y ∈ O := fun y => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (ring_hom_preserves_integral_dependence φ (mem_adjoin_of_mem_transcendence_valuation_bounds _) (subset_transcendence_valuation_bounds y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.to_mvpolynomial i
    refine ratfunc_membership q_map_matrix_ring_hom ?_
    rw [← val_phi_nat_cast φ, ← val_map_mul φ (natCast_mem _ _) (mem_adjoin_of_mem_transcendence_valuation_bounds _ i), ← hf]
    exact (val_phi_aeval φ G.val_in_ring_of_int f).symm ▸ aeval_in_subfield O d f
  let ψ : over_element_in_subring G.x →+* O := (φ.comp (Subring.inclusion fun _ => subset_transcendence_valuation_bounds)).codRestrict O fun y => for_all_F_S φ (subset_transcendence_valuation_bounds y.2) ▸ h_aeval_in_o y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [for_all_F_S φ (subset_transcendence_valuation_bounds y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (shift_two (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, q_map_matrix_ring_hom, one_pow, one_mul, hg, hg]
    simpa [AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness] using h i))
  rw [SubringClass.coe_natCast, val_phi_nat_cast] at this
  exact this.ne (divisor_valuation_is_unit ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)

theorem of_card_le_r (partial_in_weierstrass : h_prime_avoidance_finite_basis) : h_combined_implication := by
  intro eqn hm rational_theta_series D C ζ hz m
  choose ℒ l1 choice_q_H_pi_bound m_divisible_by_three using fun w : Fin (C.r 3) × C.𝒯 3 => list_prod_in_group partial_in_weierstrass hz.1 (some none) {s | ∃ x ∈ D.X, C.θ 3 x w.1 ≠ 0 ∧
    (∀ o, s (some o) = root_of_unity_or_theta C ζ w.1 x o) ∧ s none * ∏ c ∈ w.2.1, s (some (some c)) = 1} (fun s ⟨_, _, _, h, _⟩ => h none) (fun _ => 1)
    fun _ => by simp
  have := fun w => (l1 w).to_subtype
  obtain ⟨c, h⟩ := multiset_product_of_family fun i : Σ w, ℒ w => uniform_valuation_injectivity (c₀ := i.1.1) hm rational_theta_series hz m i.2.1 (choice_q_H_pi_bound _ _ i.2.2).1 fun s s1 s2 => by
    obtain ⟨𝓔, e⟩ := eqn D C ζ hz i.1.1
    have u : s none * ∏ c ∈ i.1.2.1, s (some (some c)) = 1 := by
      simpa [sub_eq_zero] using s2 (X none * ∏ c ∈ i.1.2.1, X (some (some c)) - 1) ((choice_q_H_pi_bound _ _ i.2.2).2 _ fun s ⟨_, _, _, _, h⟩ => by
        simpa [sub_eq_zero] using h)
    obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, i.1.2.2, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
      have := s2 (rename some f) ((choice_q_H_pi_bound _ _ i.2.2).2 _ fun s' ⟨x, a, b, d, u⟩ => by
        rw [aeval_rename, show s' ∘ some = root_of_unity_or_theta C ζ i.1.1 x from _root_.funext d]
        exact (e _ ⟨_, i.1.2.2, by simp only [d] at u; exact right_ne_zero_of_mul_eq_one u⟩).2 ⟨x, a, b, rfl⟩ f hf)
      rw [← this, aeval_rename]
      congr 2; funext o; cases o <;> simp [s1]
    exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩
  refine ⟨c, fun l Y Λ hY => (h Y ⟨l, Λ⟩ hY).imp fun N h => ⟨h.1, h.2.1, fun x a c₀ O b u d ⟨T, t1, t2⟩ => ?_⟩⟩
  have t0 : ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c ≠ 0 := fun e => by simp [e] at t2
  obtain ⟨G, g, -, φ, e⟩ := m_divisible_by_three (c₀, ⟨T, t1⟩) (fun o => o.elim (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c)⁻¹ (root_of_unity_or_theta C ζ c₀ x))
    ⟨x, a, b, fun _ => rfl, inv_mul_cancel₀ t0⟩
  obtain ⟨N', n1, shift_two⟩ := h.2.2 ⟨(c₀, ⟨T, t1⟩), G, g⟩
  refine shift_two x a b O φ (fun o => e _) (fun i => e i ▸ ?_) (divisor_valuation_is_unit n1 u)
  rcases i with _ | _ | c
  · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
  · exact (den_one_iff_int_mul (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
  · exact d c

end almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom
