import Proofs.valuation_wronskian_bound_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.integral_element_valuation_separation.C
open derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J Set
variable {k K M σ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M] [Fintype σ] [DecidableEq σ]

theorem power_2 {O : ValuationSubring K} [IsDiscreteValuationRing O] {π : K} (u : uniform_random_variable O π) {a : K} (m : a ∈ O) (z : a ≠ 0) : ∃ n : ℕ, O.valuation a = O.valuation π ^ n := by
  have i : Irreducible (⟨π, (O.valuation_le_one_iff π).1 u.2.1.le⟩ : O) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (le_antisymm (fun (x : O) m =>
    Ideal.mem_span_singleton'.2 (((O.valuation_le_iff _ _).1 (u.2.2 x ((O.valuation_lt_one_iff x).1 m))).imp fun _ e => Subtype.ext e))
    ((Ideal.span_singleton_le_iff_mem _).2 ((O.valuation_lt_one_iff _).2 u.2.1)))
  obtain ⟨n, ε, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, m⟩ : O)) (fun e => z (congrArg Subtype.val e)) i
  exact ⟨n, by rw [show a = ε * π ^ n from congrArg Subtype.val e, map_mul, O.valuation_unit, one_mul, map_pow]⟩
theorem swap_sum_components (j : K →+* M) (O : ValuationSubring M) (a b : K) : (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) :=
  (Valuation.isEquiv_iff_val_le_one (v := (O.comap j).valuation) (v' := O.valuation.comap j)).2 (((O.comap j).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm) a b
theorem triv {D : σ → Derivation k K K} {O : ValuationSubring K} (h : ∀ a, cone_small_valuation D O 1 a 1) {m : ℕ} (m0 : 0 < m) (g : K) : cone_small_valuation D O m g 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a, 1 ≤ O.valuation a ∧ O.valuation g ≤ O.valuation a := (le_total 1 (O.valuation g)).elim (fun l => ⟨g, l, le_rfl⟩) fun l => ⟨1, (map_one _).ge, l.trans (map_one _).ge⟩
  obtain ⟨u, m, l⟩ := h a
  rw [one_mul, pow_one] at l
  exact ⟨u, m, (a2.trans l).trans ((le_self_pow (a1.trans l) m0.ne').trans (one_mul _).ge)⟩
theorem jacobian_of_dual_is_one {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) : wronskian_det_derivation_valuation_bounds_6 D z = 1 := (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one
variable [CharZero k] [Algebra K M] [IsScalarTower k K M] {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) {y : M} {E : Option σ → Derivation k M M}
  (F : tangent_space_structure (Option.elim · y (algebraMap K M ∘ z)) E)
include f F
theorem component_eval_map (h : σ → K) : wronskian_det_derivation_valuation_bounds_6 E (Option.elim · y (algebraMap K M ∘ h)) = algebraMap K M (wronskian_det_derivation_valuation_bounds_6 D h) := by
  have _ := f.tb.isAlgebraic_field
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have c : ∀ a x, E a (algebraMap K M x) = ∑ b, (if a = some b then 1 else 0) * algebraMap K M (D b x) := fun a x =>
    (chain_property f.dual (IsScalarTower.toAlgHom k K M) (E a) x).trans (Finset.sum_congr rfl fun b _ => congrArg (· * _) (F.dual a (some b)))
  rw [wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, RingHom.map_det, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} σ).symm, ← mul_one (Matrix.det (RingHom.mapMatrix _ _)), ← Matrix.det_one (n := PUnit.{1}),
    ← Matrix.det_fromBlocks_zero₂₁ _ 0]
  refine congrArg _ (Matrix.ext ?_)
  rintro (a | a) (b | b)
  · simp [c]
  · simpa using F.dual (some a) none
  · simp [c]
  · simpa using F.dual none none

theorem def_reindex_slice (lifted_char_poly_eval : implies_full_data) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {O : ValuationSubring M} (height_data_distance : derivation_on_ideal_derivation_extension_algebraic k O) (reduction_mod_W : (∀ a, algebraMap K M a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap K M)))
    {m μ : ℕ} (m0 : 0 < m) (mu_is_nonzero : 0 < μ) {g : K} (hg : derivation_on_ideal_derivation_extension_algebraic k (O.comap (algebraMap K M)) → ∀ π, uniform_random_variable (O.comap (algebraMap K M)) π → cone_small_valuation D (O.comap (algebraMap K M)) m (g * π ^ (m - m ⌈/⌉ μ)) 1) :
    (∀ ϖ, uniform_random_variable O ϖ → cone_small_valuation E O m (algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m * ϖ ^ m) 1 ∧ ((∃ a, algebraMap K M a ∉ O) → cone_small_valuation E O m (algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m * ϖ ^ (m - 1)) 1)) ∧
    ∀ (ι : Type) (b : ι → K), ∀ w > 0, b ≠ 0 → (∀ r > 0, (∀ i π, uniform_random_variable (O.comap (algebraMap K M)) π → cone_small_valuation D (O.comap (algebraMap K M)) w (b i * π ^ (w - w ⌈/⌉ r)) 1) → μ ≤ r) →
      1 ≤ O.valuation (algebraMap K M g * y ^ m) → (∀ i, algebraMap K M (b i) * y ^ w ∈ O) → cone_small_valuation E O m (algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m) 1 := by
  rcases derivation_valuation_dichotomy k M F.fg _ _ E F O height_data_distance with h | ⟨U, i, d, p⟩
  · exact ⟨fun _ _ => ⟨triv h m0 _, fun _ => triv h m0 _⟩, fun _ _ _ _ _ _ _ _ => triv h m0 _⟩
  have y_is_nonzero : y ≠ 0 := F.tb.1.ne_zero none
  have p0 := (Valuation.pos_iff O.valuation).2 p.1
  have gb_result : algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m = algebraMap K M g / y ^ m := by rw [mul_assoc, ← mul_pow, sq, mul_inv, mul_inv_cancel_left₀ y_is_nonzero, inv_pow, div_eq_mul_inv]
  obtain ⟨-, mU, -, -, log_cubed_bound, -⟩ := valuation_extension_property_instance k M F.fg _ O U i d
  obtain ⟨⟨E', F', -⟩, ch⟩ := lifted_char_poly_eval k M F.fg _ U d.1
  obtain ⟨J, h_wronskian_commute⟩ : ∃ J, J = O.valuation (wronskian_det_derivation_valuation_bounds_6 E U) * O.valuation y := ⟨_, rfl⟩
  have L : ∀ h : σ → K, O.valuation (algebraMap K M (wronskian_det_derivation_valuation_bounds_6 D h)) * O.valuation (U i) ≤ J * ∏ b, O.valuation (algebraMap K M (h b)) := fun h => by
    rw [← component_eval_map f F, (ch _ E F).2 E' F', map_mul, mul_assoc, ← map_mul, h_wronskian_commute, mul_assoc]
    exact mul_le_mul_right ((log_cubed_bound E' F' _).1.trans_eq (Fintype.prod_option _)) _
  have A : ∀ ϖ, uniform_random_variable O ϖ → ∀ n, O.valuation (algebraMap K M g) * O.valuation (U i) ^ n ≤ J ^ m → cone_small_valuation E O m (algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m * ϖ ^ n) 1 := fun ϖ q n l => ⟨U, mU, by
    rw [gb_result, div_mul_eq_mul_div, map_div₀, map_mul, map_pow, map_pow, div_le_iff₀ (pow_pos ((Valuation.pos_iff _).2 y_is_nonzero) m), one_mul, ← mul_pow, ← h_wronskian_commute]
    exact (mul_le_mul_right (pow_le_pow_left' (p.2.2 _ q.2.1) n) _).trans l⟩
  have e_two_arg_function : O.valuation (algebraMap K M g) ≤ J ^ m → cone_small_valuation E O m (algebraMap K M g * y ^ m * (y ^ 2)⁻¹ ^ m) 1 := fun l => by simpa using A _ p 0 (by simpa using l)
  have pr : ∀ h : σ → K, (∀ b, algebraMap K M (h b) ∈ O) → ∀ s, ∏ b ∈ s, O.valuation (algebraMap K M (h b)) ≤ 1 := fun h q s => Finset.prod_le_one fun b _ => (O.valuation_le_one_iff _).2 (q b)
  by_cases al : ∀ a, algebraMap K M a ∈ O
  · have l := (L z).trans (mul_le_of_le_one_right' (pr z (fun _ => al _) _))
    have g1 := (O.valuation_le_one_iff _).2 (al g)
    rw [jacobian_of_dual_is_one f, map_one, map_one, one_mul] at l
    refine ⟨fun ϖ q => ⟨A ϖ q m ((mul_le_of_le_one_left' g1).trans (pow_le_pow_left' l m)), fun ⟨a, n⟩ => absurd (al a) n⟩, fun ι b w kronecker_delta_index index_three _ o q => ⟨_, ?_, by
      rw [jacobian_of_dual_is_one F, map_one, one_pow, mul_one, gb_result, map_div₀]
      exact div_le_one_of_le₀ (g1.trans (o.trans ((map_mul _ _ _).trans_le (mul_le_of_le_one_left' g1)))) zero_le⟩⟩
    obtain ⟨t, index_three⟩ := Function.ne_iff.1 index_three
    have := (O.valuation_le_one_iff _).2 (mul_mem (al (b t)⁻¹) (q t))
    rw [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).2 index_three), map_pow, pow_le_one_iff kronecker_delta_index.ne'] at this
    rintro (_ | a)
    exacts [(O.valuation_le_one_iff _).1 this, al _]
  have coefficientwise_derivation_on_polynomial : derivation_on_ideal_derivation_extension_algebraic k (O.comap (algebraMap K M)) := ⟨reduction_mod_W.resolve_left al, fun c => show algebraMap K M _ ∈ O from IsScalarTower.algebraMap_apply k K M c ▸ height_data_distance.2 c⟩
  rcases derivation_valuation_dichotomy k K f.fg _ z D f _ coefficientwise_derivation_on_polynomial with h | ⟨u, e, d', q⟩
  · obtain ⟨a, n⟩ := not_forall.1 al
    have a1 := not_le.1 (mt (O.valuation_le_one_iff _).1 n)
    obtain ⟨u, mu, l⟩ := triv h m0 (g * a ^ m)
    rw [one_mul, ← map_pow, swap_sum_components, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← le_mul_inv_iff₀ (pow_pos (one_pos.trans a1) m), ← inv_pow, ← mul_pow, ← map_inv₀] at l
    replace l := l.trans (pow_le_pow_left' ((mul_le_mul_right (p.2.2 _ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ a1)) _).trans ((L u).trans (mul_le_of_le_one_right' (pr u mu _)))) m)
    have := fun ϖ q n => A ϖ q n ((mul_le_of_le_one_right' (pow_le_one' p.2.1.le n)).trans l)
    exact ⟨fun ϖ q => ⟨this ϖ q _, fun _ => this ϖ q _⟩, fun _ _ _ _ _ _ _ _ => e_two_arg_function l⟩
  have _ := height_data_distance.1
  have _ := coefficientwise_derivation_on_polynomial.1
  have mu := (valuation_extension_property_instance k K f.fg _ _ u e d').2.1
  have u0 := (map_ne_zero (algebraMap K M)).2 q.1
  obtain ⟨α, hα⟩ := power_2 p (mu e) u0
  have α0 : 0 < α := Nat.pos_of_ne_zero fun t => q.2.1.not_ge ((map_one _).ge.trans ((swap_sum_components _ O 1 _).2 (by rw [hα, t, map_one, map_one, pow_zero])))
  obtain ⟨c, c0, eval_map_algebraMap_commutes_congruence_valuation_properties⟩ : ∃ c ≠ 0, wronskian_det_derivation_valuation_bounds_6 D u = c * u e := ⟨_, div_ne_zero ((lifted_char_poly_eval k K f.fg _ u d'.1).2 z D f).1 q.1, (div_mul_cancel₀ _ q.1).symm⟩
  have l := L u
  rw [eval_map_algebraMap_commutes_congruence_valuation_properties, ← Finset.prod_erase_mul _ _ (Finset.mem_univ e), map_mul, map_mul, mul_right_comm, ← mul_assoc, mul_le_mul_iff_left₀ ((Valuation.pos_iff _).2 u0)] at l
  replace l := l.trans (mul_le_of_le_one_right' (pr u mu _))
  have T : ∀ (n r : ℕ) x π, 0 < r → uniform_random_variable (O.comap (algebraMap K M)) π → (cone_small_valuation D (O.comap (algebraMap K M)) n (x * π ^ (n - n ⌈/⌉ r)) 1 ↔
      O.valuation (algebraMap K M x) ≤ O.valuation (algebraMap K M c) ^ n * O.valuation (U i) ^ (α * (n ⌈/⌉ r))) := fun n r x π poly_f t => by
    have s : n ⌈/⌉ r + (n - n ⌈/⌉ r) = n := Nat.add_sub_cancel' ((ceilDiv_le_iff_le_mul poly_f).2 (Nat.le_mul_of_pos_left n poly_f))
    rw [(height_function_diameter_properties_from_analyticity k K f.fg _ z D f _ coefficientwise_derivation_on_polynomial).2.1 u e n _ _ d' q, one_mul, map_mul, map_pow, le_antisymm (q.2.2 _ t.2.1) (t.2.2 _ q.2.1), eval_map_algebraMap_commutes_congruence_valuation_properties, map_mul, mul_pow, ← congrArg ((O.comap (algebraMap K M)).valuation (u e) ^ ·) s, pow_add, ← mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 q.1) _), ← map_pow, ← map_pow, ← map_mul, swap_sum_components, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hα, ← pow_mul]
  have G := (T m μ g _ mu_is_nonzero q).1 (hg coefficientwise_derivation_on_polynomial _ q)
  have B : ∀ n, m ≤ α * (m ⌈/⌉ μ) + n → O.valuation (algebraMap K M g) * O.valuation (U i) ^ n ≤ J ^ m := fun n s => by
    refine (mul_le_mul_left G _).trans (le_trans ?_ (pow_le_pow_left' l m))
    rw [mul_assoc, ← pow_add, mul_pow]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' p.2.1.le s) _
  have poly_f : 0 < α * (m ⌈/⌉ μ) := Nat.mul_pos α0 (Nat.pos_of_ne_zero fun t => m0.not_ge ((ceilDiv_le_iff_le_mul mu_is_nonzero).1 t.le))
  refine ⟨fun ϖ t => ⟨A ϖ t _ (B _ (by omega)), fun _ => A ϖ t _ (B _ (by omega))⟩, fun ι b w kronecker_delta_index _ extended_model o hb => e_two_arg_function ?_⟩
  have Y : 1 < O.valuation (algebraMap K M c * y) := not_le.1 fun t => by
    rw [map_mul, map_pow] at o
    refine ((mul_le_mul_left G _).trans_lt ?_).not_ge o
    rw [mul_right_comm, ← mul_pow, ← map_mul]
    exact (mul_le_of_le_one_left' (pow_le_one' t m)).trans_lt (pow_lt_one₀ zero_le p.2.1 poly_f.ne')
  have Y' := p.2.2 (algebraMap K M c * y)⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ Y)
  simpa using B 0 (((ceilDiv_le_iff_le_mul mu_is_nonzero).1 le_rfl).trans (Nat.mul_le_mul_right _ (extended_model α α0 fun t π s => (T w α _ π α0 s).2 (by
    have x1 : O.valuation (algebraMap K M (b t / c ^ w)) ≤ O.valuation (U i) ^ w := by
      rw [map_div₀, map_pow, ← mul_div_mul_right _ _ (pow_ne_zero w y_is_nonzero), ← mul_pow, div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hb t))).trans (pow_le_pow_left' Y' w)
    rw [← div_le_iff₀' (pow_pos ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0)) w), ← map_pow, ← map_pow, ← map_div₀, ← map_div₀]
    by_cases x0 : b t / c ^ w = 0
    · simp [x0]
    obtain ⟨n, hn⟩ := power_2 q (a := b t / c ^ w) ((O.valuation_le_one_iff _).1 (x1.trans (pow_le_one' p.2.1.le w))) x0
    rw [← map_pow] at hn
    rw [le_antisymm ((swap_sum_components _ O _ _).1 hn.le) ((swap_sum_components _ O _ _).1 hn.ge), map_pow, map_pow, hα, ← pow_mul, pow_le_pow_iff_right_of_lt_one₀ p0 p.2.1] at x1 ⊢
    exact Nat.mul_le_mul_left α ((ceilDiv_le_iff_le_mul α0).2 x1)))))
end transcendence_main_conjectures.integral_element_valuation_separation.C
