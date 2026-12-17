module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (monotone_growth_bound hG) hij b')

private theorem iterate_le_lift_bound {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 h.1 hk le_rfl).trans (h.2 b)

private theorem sum_le_lift (hG : good_function_structure_probabilistic_independence_bounds G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem g_sq_plus_g_le_lift (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem add_pow_le_lift (hG : good_function_structure_probabilistic_independence_bounds G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem predicate_g_monotone {g g' : ℕ} (h : g ≤ g') {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : field_extension_data g X y c w) :
    field_extension_data g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => monotone_in_degree_parameter_height_bound_implication_chain h (hs.size.1 j),
    fun l => monotone_in_degree_parameter_height_bound_implication_chain h (hs.size.2.1 l), fun i => monotone_in_degree_parameter_height_bound_implication_chain h (hs.size.2.2 i)⟩

private theorem compatible_map_preserved_under_composition {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : structure_equivalence_under_substitution w w') (f : κ → τ) : structure_equivalence_under_substitution (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem aeval_ring_homomorphism_commute {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem aeval_matrix_det_eq_det {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end approximation_condition_weighted_triple_approximation

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_eq_phi_on_sub (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  simp [ha]

private lemma valuation_zero_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_on_sub z (zero_mem z.A)]
  exact map_zero z.φ

private lemma valuation_one_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_on_sub z (one_mem z.A)]
  exact map_one z.φ

private lemma val_int (z : valuation_data_diophantine_approximation_framework_2 K F) (m : ℤ) : z.val (m : K) = m := by
  rw [val_eq_phi_on_sub z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma valuation_additive_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_phi_on_sub z (add_mem ha hb), val_eq_phi_on_sub z ha, val_eq_phi_on_sub z hb, ← map_add]
  rfl

private lemma valuation_multiplicative_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_on_sub z (mul_mem ha hb), val_eq_phi_on_sub z ha, val_eq_phi_on_sub z hb, ← map_mul]
  rfl

private lemma ultrafilter_val_inv (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [valuation_zero_height_bound_algebraic_independence]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← valuation_multiplicative_height_bound_algebraic_independence z ha ha', mul_inv_cancel₀ h0, valuation_one_height_bound_algebraic_independence]

private lemma valuation_sum_mem_and_additive (z : valuation_data_diophantine_approximation_framework_2 K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_zero_height_bound_algebraic_independence, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [valuation_additive_height_bound_algebraic_independence z (hf a) ih.1, ih.2]⟩

private lemma valuation_aeval_mem_and_commutes (z : valuation_data_diophantine_approximation_framework_2 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, val_int z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [valuation_additive_height_bound_algebraic_independence z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [valuation_multiplicative_height_bound_algebraic_independence z hp.1 (hw i), hp.2]⟩

private lemma valuation_commutes_with_det (z : valuation_data_diophantine_approximation_framework_2 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, val_eq_phi_on_sub z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, val_eq_phi_on_sub z (hM i j)]

end Point

private theorem number_field_discriminant_log_bound (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem height_nonneg_height_bound_algebraic_independence {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem ring_homomorphism_invariance_field_extension_transfer {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : trivial_square_zero_spec ρ x v) :
    trivial_square_zero_spec ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, det_bound_divisibility, h_matrix_identity_2, hsum⟩ := h
  refine ⟨fun i => by rw [← aeval_ring_homomorphism_commute, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aeval_matrix_det_eq_det, ← aeval_ring_homomorphism_commute, ← aeval_matrix_det_eq_det]
    exact (map_ne_zero f).2 det_bound_divisibility
  · beta_reduce
    rw [h_matrix_identity_2]
    split_ifs <;> simp
  · simp_rw [← aeval_ring_homomorphism_commute, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem valuation_transfer_field_extension_transfer (z : valuation_data_diophantine_approximation_framework_2 K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (boolean_component_weight : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : trivial_square_zero_spec ρ x' v')
    (ht : trivial_square_zero_spec ρ x v) :
    trivial_square_zero_spec ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [valuation_one_height_bound_algebraic_independence z, valuation_zero_height_bound_algebraic_independence z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact valuation_aeval_mem_and_commutes z x' hx _
    have hs := valuation_sum_mem_and_additive z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (boolean_component_weight s l) (hP l).1
    rw [ht'.2.2.2 s i, valuation_zero_height_bound_algebraic_independence] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [valuation_multiplicative_height_bound_algebraic_independence z (boolean_component_weight s l) (hP l).1, (hP l).2]

private theorem valuation_compatibility_field_extension_transfer (z : valuation_data_diophantine_approximation_framework_2 K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (boolean_component_weight : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (h_mul_self_sqrt : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (boolean_component_weight _ _) (hinv _)
  rw [cauchy_determinant, (valuation_commutes_with_det z _ hM).2, cauchy_determinant]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [valuation_multiplicative_height_bound_algebraic_independence z (boolean_component_weight _ _) (hinv _), ultrafilter_val_inv z (hx _) (hinv _), hxv, h_mul_self_sqrt]

end Tangent

theorem main_theorem_field_extension_transfer_2 : field_prop_lift_preserves_field_extension_transfer_10 := by
  intro basis G G' hL f_is_additive quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c boolean_component_weight hat h_zero_condition hdisc hc
  classical
  have hG := hL.1
  obtain ⟨height_closed_under_ring_ops, bounded_degree_polynomial_representation_height_integrality_etal, dependent, -, -, -, -, -, norm, -⟩ := f_is_additive
  obtain ⟨X, c', x', T, hT, log_height_upper_bound_height_bounds_and_monotonicity, hspec, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := fib g σ ν F ρ S x v c hcard hρ hS boolean_component_weight hat
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := S.U ⊕ S.T, y := S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl), indep := log_height_upper_bound_height_bounds_and_monotonicity.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have bounded_dependence : ∀ l, bounded_dependence_with_constant (G g) E.y (x' l) := log_height_upper_bound_height_bounds_and_monotonicity.size.2.1
  have h_antidiag_card_bound := log_height_upper_bound_height_bounds_and_monotonicity.card_le
  have h_g_dominates : g ≤ G g := monotone_growth_bound hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, h_alg_indep_apply, h_second_component_6, h_coeff_degree_2⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => bounded_dependence _⟩ hind
    exact ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding (iterate_le_lift_bound hL (k := 2) (by norm_num) g) h_second_component_6,
      compatible_map_preserved_under_composition hspec (Sum.inr ∘ Sum.inl) H h_coeff_degree_2⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : structure_equivalence_under_substitution x' x := compatible_map_preserved_under_composition hspec Sum.inr
  have pderiv_det_ne_zero : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply boolean_component_weight.2.1
    rw [aeval_matrix_det_eq_det] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [aeval_ring_homomorphism_commute, map_zero] at this
  obtain ⟨shift_deriv, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [aeval_ring_homomorphism_commute, map_zero]; exact house_zero_eq_zero_house_function_and_theta_polynomials i)) pderiv_det_ne_zero
    (AlgebraicIndependent.of_comp K₀.val hind)
  have h_coord_eq : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (shift_deriv s (x'' l))
  have h_eventually_all_2 : trivial_square_zero_spec ρ x' v' := h_coord_eq ▸ ring_homomorphism_invariance_field_extension_transfer ι htan
  obtain ⟨-, h_val_pos, h_j_in_q⟩ := quot g σ ν X.K ρ x' v' hcard hρ h_eventually_all_2
  have bounded_dependence_3 : ∀ s l, bounded_dependence_with_constant (G (G g)) E.y (v' s l) :=
    fun s l => (bounded_degree_polynomial_representation_height_integrality_etal E (G g) (σ ⊕ ν)).1 x' _ bounded_dependence (h_val_pos s l)
  have bounded_dep_composed : ∀ I, bounded_dependence_with_constant (G (G g)) E.y (cauchy_determinant x' v' I) :=
    fun I => (bounded_degree_polynomial_representation_height_integrality_etal E (G g) (σ ⊕ ν)).1 x' _ bounded_dependence (h_j_in_q I)
  have h_bounded_dependence_3 : ∀ l, bounded_dependence_with_constant (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (height_closed_under_ring_ops E (G g) _ _ (bounded_dependence l) (bounded_dependence l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // cauchy_determinant x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let interpolation_valuation_bound := shift_deriv.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have det_ratio_eq : ∀ β : B, ι (wronskian_determinant_diophantine_approximation_framework_2_2 interpolation_valuation_bound (u β)) = cauchy_determinant x' v' β.1 := by
    intro β
    rw [wronskian_determinant_diophantine_approximation_framework_2_2, cauchy_determinant, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [interpolation_valuation_bound, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := add_pow_le_lift hG hσ hcard
    have h3 := monotone_growth_bound hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, h_j_bound_2⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (predicate_g_monotone (monotone_growth_bound hG _) log_height_upper_bound_height_bounds_and_monotonicity) K₀ hFG ι (card σ) interpolation_valuation_bound (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => monotone_in_degree_parameter_height_bound_implication_chain (monotone_growth_bound hG _) (bounded_dependence _))
    fun a => ⟨fun h0 => a.2 (by rw [← det_ratio_eq, h0, map_zero]), by rw [det_ratio_eq]; exact bounded_dep_composed _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := monotone_growth_bound hG _
  have h2 : G (G g) ≤ G (G (G g)) := monotone_growth_bound hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := monotone_growth_bound hG _
  have h_card_avoidance : bounded_family_operations (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have ceiling_quotient_formula := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have degree_formula_local_embedding_approximation := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have unit_shift_lemma := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have pair_four_eq_neg_2 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at unit_shift_lemma pair_four_eq_neg_2
      have pair_five_eq_inv := Nat.mul_le_mul hσ hcard
      have bounded_isotropic_set_cardinality := g_sq_plus_g_le_lift hG g
      have ackermann_7_realization : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact ackermann_7_realization.trans (sum_le_lift hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact monotone_in_degree_parameter_height_bound_implication_chain h3 (h𝒢.2 f hf)
      · exact monotone_in_degree_parameter_height_bound_implication_chain (h2.trans h3) (bounded_dependence_3 _ _)
      · exact monotone_in_degree_parameter_height_bound_implication_chain (h2.trans h3) (h_bounded_dependence_3 _)
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at h_antidiag_card_bound ⊢; omega, ?_⟩
    rintro (j | l)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (h1.trans (h2.trans h3)) (log_height_upper_bound_height_bounds_and_monotonicity.size.1 j)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (h1.trans (h2.trans h3)) (bounded_dependence l)
  obtain ⟨h, h_bounded_poly, height_bound_with_discriminant_height_and_lattice_definitions, existence_special_eigenvector⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' weighted_monomial_function log_height_upper_bound_height_bounds_and_monotonicity.top h_card_avoidance
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let bounded_degree_condition_witness_weighted_valuation : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ bounded_degree_condition_witness_weighted_valuation = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, bounded_dependence_with_constant (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := monotone_growth_bound hG (G (G (G (G g))))
      rintro (j | l)
      · exact monotone_in_degree_parameter_height_bound_implication_chain (h1.trans (h2.trans (h3.trans h4))) (log_height_upper_bound_height_bounds_and_monotonicity.size.1 j)
      · exact monotone_in_degree_parameter_height_bound_implication_chain (h1.trans (h2.trans (h3.trans h4))) (bounded_dependence l)
    obtain ⟨H, h_alg_indep_apply, h_second_component_6, hH⟩ := norm E _ _ (Sum.elim c' x') bounded_degree_condition_witness_weighted_valuation h hTm hw h_bounded_poly height_bound_with_discriminant_height_and_lattice_definitions
    refine ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding (iterate_le_lift_bound hL (k := 6) (by norm_num) g) h_second_component_6, ?_⟩
    have h_generic : Sum.elim c x ∘ bounded_degree_condition_witness_weighted_valuation = S.combined_evaluation_algebraic_independence_bounding c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← h_generic]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, h_z_mem, hzw⟩ := existence_special_eigenvector F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have h_s_c_ne_zero : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have h_exists_poly : ∀ s l, v' s l ∈ z.A := fun s l => h_z_mem _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have h_inv_f_in_a : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => h_z_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have h_mul_self_sqrt : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ boolean_component_weight).1 _ (valuation_transfer_field_extension_transfer z hxA h_exists_poly hxv h_eventually_all_2 boolean_component_weight)) s) l
  have index_bound : ∀ I, z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I :=
    valuation_compatibility_field_extension_transfer z hxA h_inv_f_in_a h_exists_poly hxv h_mul_self_sqrt
  obtain ⟨a, b, ha, hb, hlt⟩ := h_zero_condition
  have quotient_mv_poly_prop : ∀ I, cauchy_determinant x v I ≠ 0 → cauchy_determinant x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← index_bound, h0, valuation_zero_height_bound_algebraic_independence])
  let a' : InfinitePlace F → B := fun w => ⟨a w, quotient_mv_poly_prop _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, quotient_mv_poly_prop _ (hb w)⟩
  have hframe :
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 interpolation_valuation_bound (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b := by
    have ceiling_quotient_formula : ∀ β : B, z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 interpolation_valuation_bound (u β))) = cauchy_determinant x v β.1 :=
      fun β => by rw [det_ratio_eq, index_bound]
    have degree_formula_local_embedding_approximation : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [height_sum_diophantine_approximation_framework_2_2, ceiling_quotient_formula, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((degree_formula_local_embedding_approximation (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (degree_formula_local_embedding_approximation (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have nonneg_product_3 : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => height_nonneg_height_bound_algebraic_independence (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc nonneg_product_3 hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 interpolation_valuation_bound (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, nonneg_product_3]
    have ceiling_quotient_formula : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have degree_formula_local_embedding_approximation : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (h_g_dominates.trans h1) 1
    have unit_shift_lemma : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have pair_four_eq_neg_2 : 0 ≤ height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_thousand_le : G (G (G g) + g') ≤ G' g' := by
    have ceiling_quotient_formula : G (G g) ≤ G (G g') := iterate_monotone_teichmuller_lift_construction_3 hG (i := 2) le_rfl (by omega)
    have degree_formula_local_embedding_approximation : g' ≤ G (G g') := iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (sum_le_lift hG ceiling_quotient_formula degree_formula_local_embedding_approximation)).trans (iterate_le_lift_bound hL (k := 4) (by norm_num) g')
  have h_g_le_g_prime : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast h_thousand_le
  obtain ⟨H, h_alg_indep_apply, h_property, h_continuous_on, h_coeff_degree_2⟩ := h_j_bound_2 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => h_z_mem f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right h_g_le_g_prime (number_field_discriminant_log_bound F).le).trans hdisc)
    (fun j => by rw [h_s_c_ne_zero]; exact (mul_le_mul_of_nonneg_right h_g_le_g_prime (height_nonneg_height_bound_algebraic_independence _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => h_alg_indep_apply (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (h_property.trans (iterate_le_lift_bound hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact h_continuous_on β
  · rw [eval_rename]
    convert h_coeff_degree_2 using 3
    funext i
    simp [hT, hxv]

end bounded_height_framework.V.algebraic_independence_bounding.Field
