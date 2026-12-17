import Proofs.derivation_valuation_bound_2
import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.jacobian_transcendence.C
open derivation_approximation_framework Set Filter
open reduction_valuation_roth (Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O O' : ValuationSubring K} {π π' h : K}

theorem power_2 (d : derivation_on_ideal_derivation_extension_algebraic k O) (u : uniform_random_variable O π) {a : K} (m : a ∈ O) (n : a ≠ 0) : ∃ c, O.valuation a = O.valuation π ^ c := by
  have := d.1
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p : ∀ a ∈ O, a ≠ 0 → ∃ c, O.valuation a = O.valuation ϖ ^ c := fun a m n => by
    obtain ⟨c, v, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨a, m⟩ : O)) (fun e => n (congrArg Subtype.val e)) i
    exact ⟨c, by simpa using congrArg (fun x : O => O.valuation x) e⟩
  have l : O.valuation ϖ < 1 := (O.valuation_lt_one_iff ϖ).1 i.not_isUnit
  obtain ⟨c, e⟩ := p π ((O.valuation_le_one_iff π).1 u.2.1.le) u.1
  rw [le_antisymm (e.trans_le (pow_le_of_le_one zero_le l.le fun z => u.2.1.ne (by rw [e, z, pow_zero]))) (u.2.2 _ l)]
  exact p a m n
theorem eventually_valuation_power_lt_one (d : derivation_on_ideal_derivation_extension_algebraic k O) (u : uniform_random_variable O π) (l : O.valuation h < 1) (ψ : K) : ∀ᶠ n in atTop, h ^ n * ψ ∈ O := by
  by_cases m : ψ ∈ O
  · exact .of_forall fun n => mul_mem (pow_mem ((O.valuation_le_one_iff h).1 l.le) n) m
  have n : ψ ≠ 0 := fun z => m (z ▸ O.zero_mem)
  obtain ⟨c, e⟩ := power_2 d u ((O.mem_or_inv_mem ψ).resolve_left m) (inv_ne_zero n)
  refine (eventually_ge_atTop c).mono fun n' q => (O.valuation_le_one_iff _).1 ?_
  rw [← map_one O.valuation, ← inv_mul_cancel₀ n, map_mul, map_mul, map_pow, e]
  exact mul_le_mul' ((pow_le_pow_left' (u.2.2 h l) _).trans (pow_le_pow_right_of_le_one' u.2.1.le q)) le_rfl
theorem preimage_2 {a : K} (n : a ∉ O) : O.valuation a⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff a).1 n))
theorem top (d : derivation_on_ideal_derivation_extension_algebraic k O) (u : uniform_random_variable O π) (u' : uniform_random_variable O' π') (l : O ≤ O') : O = O' := le_antisymm l fun a m => by_contra fun n => by
  obtain ⟨c, q⟩ := (eventually_valuation_power_lt_one d u (preimage_2 n) π'⁻¹).exists
  have := (O'.valuation_le_one_iff _).2 (mul_mem (pow_mem m c) (l q))
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ fun z : a = 0 => n (z ▸ O.zero_mem), one_pow, one_mul, map_inv₀] at this
  exact u'.2.1.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u'.1))).1 this)
variable [CharZero k]
theorem ack_le_add_iter {S : Type} [Fintype S] {P : S → ValuationSubring K} (i : P.Injective) (d : ∀ s, derivation_on_ideal_derivation_extension_algebraic k (P s) ∧ ∃ π, uniform_random_variable (P s) π) (s : S) {Ψ : Set K} (f : Ψ.Finite) :
    ∃ ρ, (P s).valuation ρ = 1 ∧ ∀ s' ≠ s, ∀ ψ ∈ Ψ, ρ * ψ ∈ P s' := by
  classical
  have : ∀ s', ∃ h, (P s).valuation h = 1 ∧ (∀ r, (P r).valuation h ≤ 1) ∧ (s' ≠ s → (P s').valuation h < 1) := fun s' => by
    by_cases e : s' = s
    · exact ⟨1, map_one _, fun _ => (map_one _).le, fun n => (n e).elim⟩
    obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 fun l => e (i (top (d s).1 (d s).2.choose_spec (d s').2.choose_spec l)).symm
    obtain ⟨c, q⟩ := (finite_iUnion fun r => Set.Subsingleton.finite (s := {c : k | (P r).valuation (x - algebraMap k K c) < 1}) fun c p c' p' => by_contra fun z => by
      have := mul_lt_one_of_lt_of_le ((P r).valuation.map_sub_lt p' p) (((P r).valuation_le_one_iff _).2 ((d r).1.2 (c - c')⁻¹))
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_mul, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 z), map_one, map_one] at this
      exact this.false).exists_notMem
    replace q : ∀ r, 1 ≤ (P r).valuation (x - algebraMap k K c) := fun r => not_lt.1 fun l => q (mem_iUnion.2 ⟨r, l⟩)
    refine ⟨(x - algebraMap k K c)⁻¹, ?_, fun r => (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ (q r)), fun _ => preimage_2 fun z => n (sub_add_cancel x _ ▸ add_mem z ((d s').1.2 c))⟩
    rw [map_inv₀, le_antisymm (((P s).valuation_le_one_iff _).2 (sub_mem m ((d s).1.2 c))) (q s), inv_one]
  choose h a b c using this
  obtain ⟨n, q⟩ := (eventually_all.2 fun s' : {s' // s' ≠ s} => (eventually_all_finite f).2 fun ψ _ => eventually_valuation_power_lt_one (h := ∏ r, h r) (d s').1 (d s').2.choose_spec (by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s'.1)]
    exact mul_lt_one_of_lt_of_le (c _ s'.2) (Finset.prod_le_one' fun r _ => b r _)) ψ).exists
  exact ⟨_, by simp only [map_pow, map_prod, a, Finset.prod_const_one, one_pow], fun s' e => q ⟨s', e⟩⟩
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {ν m : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
variable (D ν O m g γ) in
def height_growth_analytic : Prop := ∀ π, uniform_random_variable O π → cone_small_valuation D O m (g * π ^ ν) γ
omit [CharZero k] in
theorem height_growth_analytic.smul (a : height_growth_analytic O D ν m g γ) (l : O.valuation h * γ ≤ γ') (e : g' = h * g) : height_growth_analytic O D ν m g' γ' := fun π u => by
  rw [e, mul_assoc]
  exact (a π u).smul l
omit [CharZero k] in
theorem height_growth_analytic.joint_filter {γ : O.ValueGroup} (a : height_growth_analytic O D ν m g γ) (l : h ∈ O) (e : g' = h * g) : height_growth_analytic O D ν m g' γ := a.smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff h).2 l)) e
variable (f : tangent_space_structure z D)
include f
theorem divisibility_condition_valuation_characterization (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (d : derivation_on_ideal_derivation_extension_algebraic k O) {u : σ → K} {i : σ} (v : transcendence_basis_special_element k O u i) (w : uniform_random_variable O (u i)) (e : μ O = 0) :
    height_growth_analytic O D (m - m ⌈/⌉ μ O) m g 1 ↔ O.valuation (g * u i ^ m) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D u ^ m) := by
  have a := fun g => (height_function_diameter_properties_from_analyticity k K f.fg σ z D f O d).2.1 u i m g 1 v w
  rw [e, ceilDiv_zero, Nat.sub_zero, map_pow, ← one_mul (O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m)]
  refine ⟨fun h => (a _).1 (h _ w), fun h π p => (a _).2 (le_trans ?_ h)⟩
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (w.2.2 π p.2.1) m)
theorem sigma_tendsto_at_top (differential_ideal_condition_holds_algebraic_independence_transfer_4 : def_differential_ideal_condition) (tag_of : uniform_bounded_property) {l : ℕ} (le_E_j : 0 < l) {y : σ → K} (tb : IsTranscendenceBasis k y) (degree_bound_s : g ≠ 0) (hg : ∀ a ∈ insert 1 (range y), type_g D μ l (fun _ => 1) (g * a))
    {Φ : Set K} (pull_preserves_finite_type : Φ.Finite) : ∃ m > 0, ∃ t ≠ 0, ∀ φ ∈ Φ, type_g D μ m (fun _ => 1) (φ * t) := by
  have := pull_preserves_finite_type.fintype
  obtain ⟨d, d0, L, q⟩ := tag_of k K σ Φ y Subtype.val fun _ => tb.isAlgebraic_field.1 _
  refine ⟨l * (L + 1), by positivity, d * g ^ (L + 1), mul_ne_zero d0 (pow_ne_zero _ degree_bound_s), fun φ p O o => ?_⟩
  obtain ⟨a, s, a0, e⟩ := height_attained y O
  have r : ∀ n, type_g D μ (l * (n + 1)) (fun _ => 1) ((g * a) ^ n * g) := fun n => by
    induction n with
    | zero => simpa using hg 1 (mem_insert _ _)
    | succ n ih => simpa only [mul_one, pow_succ, mul_right_comm _ g, Nat.mul_succ l (n + 1)] using ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K f.fg σ z D f μ _ _).2.2 _ ih).1 _ _ _ (hg a s)
  refine height_growth_analytic.joint_filter (r L O o) (h := d * φ / a ^ L) ((O.valuation_le_one_iff _).1 ?_) (by rw [mul_pow]; field_simp; ring)
  rw [map_div₀, map_mul, map_pow, e]
  exact div_le_one_of_le₀ ((mul_le_mul' le_rfl (valuation_le_height (Subtype.val : Φ → K) O ⟨φ, p⟩)).trans (q O o.2)) zero_le
theorem construct_data_from_embedding (monomial_weight : valuation_extension_property_derivation_approximation_framework) (b : K) {T T₀ : Finset K} (hT : ∀ t ∈ T, t ∈ O) (pull_preserves_finite_type : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ t ∈ T₀, t ∈ O) → μ O = 1) {u : σ → K} {i : σ} (v : transcendence_basis_special_element k O u i) {N : Finset K → (σ → K) → Prop}
    (nb : ∀ u (T : Finset K), transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, N A u ∧ ∀ a ∈ A, a ∈ O) : ∃ (u : σ → K) (A : Finset K) (C : ℕ), transcendence_basis_special_element k O u i ∧ uniform_random_variable O (u i) ∧
      (N A u ∧ T ⊆ A ∧ ∀ U, derivation_on_ideal_derivation_extension_algebraic k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ (∀ a ∈ A, a ∈ O) ∧ u i ^ C * b ∈ O := by
  classical
  obtain ⟨d, -, ⟨π, p⟩, q, -⟩ := monomial_weight k K f.fg σ O u i v
  replace q := q π p
  rw [← Function.update_self i π u] at p
  generalize Function.update u i π = u at p q
  obtain ⟨C, c, c'⟩ := ((eventually_valuation_power_lt_one d p p.2.1 b).and ((eventually_all_finset T₀).2 fun τ _ => eventually_valuation_power_lt_one d p p.2.1 τ)).exists
  obtain ⟨A, s, n, a⟩ := nb u (T ∪ T₀.image (u i ^ C * ·)) q p fun t r => (Finset.mem_union.1 r).elim (hT t) fun r => by
    obtain ⟨τ, r', rfl⟩ := Finset.mem_image.1 r
    exact c' τ r'
  refine ⟨u, A, C, q, p, ⟨n, Finset.subset_union_left.trans s, fun U o w x => pull_preserves_finite_type U o fun τ r => (U.valuation_le_one_iff τ).1 ?_⟩, a, c⟩
  simpa only [map_mul, map_pow, x, one_pow, one_mul] using (U.valuation_le_one_iff _).2 (w _ (s (Finset.mem_union_right _ (Finset.mem_image_of_mem _ r))))
theorem combined_construction (monomial_weight : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (b : K) (tr : Transcendental k b) (hb : ∀ O, μ O ≠ 0 → b ∈ O) (e : ℕ) (T : ValuationSubring K → Finset K) (hT : ∀ O, ∀ t ∈ T O, t ∈ O)
    (T₀ : Finset K) (pull_preserves_finite_type : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ t ∈ T₀, t ∈ O) → μ O = 1) (sc_iterate_predicate : ∀ Φ : Set K, Φ.Finite → ∃ m > 0, ∃ t ≠ 0, ∀ φ ∈ Φ, type_g D μ m (fun _ => 1) (φ * t))
    (𝒢 : Set (ValuationSubring K)) (transcendence_basis_valuation_lt_one : ∀ O ∈ 𝒢, ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i) (fin : {O ∈ 𝒢 | μ O = 0}.Finite) (R : ℕ → Submodule k K) (fg : ∀ m, (R m).FG)
    (m_theorem : ∀ m, ∀ g ∈ R m, type_g D μ m (fun _ => 1) g) (pu : ∀ m g, (∀ O ∈ 𝒢, height_growth_analytic O D (m - m ⌈/⌉ μ O) m g 1) → g ∈ R m) (N : Finset K → (σ → K) → σ → ValuationSubring K → Prop)
    (nb : ∀ O u i (T : Finset K), transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, N A u i O ∧ ∀ a ∈ A, a ∈ O) :
    ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ N A u i O ∧ T O ⊆ A ∧ (∀ U, derivation_on_ideal_derivation_extension_algebraic k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧
      (∀ _ : Fintype A, type_g D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t) ∧ O.valuation (t * u i ^ m) = O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m := by
  classical
  have height_data_distance : ∀ O ∈ 𝒢, derivation_on_ideal_derivation_extension_algebraic k O := fun O m => let ⟨u, i, v⟩ := transcendence_basis_valuation_lt_one O m; (monomial_weight k K f.fg σ O u i v).1
  choose u₀ i v₀ using fun O : {O ∈ 𝒢 | μ O = 0} => transcendence_basis_valuation_lt_one O O.2.1
  choose u A C v w n a c using fun O => construct_data_from_embedding f monomial_weight b (hT _) pull_preserves_finite_type (v₀ O) (N := fun A u => N A u (i O) O) fun u => nb O u (i O)
  have := fin.fintype
  have h_finite_image := fun O => Finite.image2 (fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) ((A O).finite_toSet.insert 1) (finite_Iio (C O))
  choose ρ r1 r2 using fun O => ack_le_add_iter (k := k) Subtype.val_injective (fun O => ⟨height_data_distance _ O.2.1, _, w O⟩) O (h_finite_image O)
  have h_fintype_8 := finite_iUnion fun O => (h_finite_image O).image (ρ O * ·)
  have h_mem_iunion := fun O ψ p => mem_iUnion_of_mem (s := fun O => (ρ O * ·) '' image2 (fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) (insert 1 (A O : Set K)) (Iio (C O))) O (mem_image_of_mem _ (x := ψ) p)
  generalize iUnion _ = Φ at h_fintype_8 h_mem_iunion
  obtain ⟨m, m0, t₀, t0, ht₀⟩ := sc_iterate_predicate _ (h_fintype_8.insert 1)
  let V : Submodule k K :=
    { carrier := {t | ∀ U ∈ 𝒢, ∀ φ, φ = 1 ∨ μ U ≠ 0 ∧ φ ∈ Φ → height_growth_analytic U D (m - m ⌈/⌉ μ U) m (φ * t) 1}
      add_mem' := fun p q U s φ x π y => by rw [mul_add, add_mul]; exact (p U s φ x π y).add (q U s φ x π y)
      zero_mem' := fun U _ φ _ π _ => ⟨0, fun _ => U.zero_mem, by simp⟩
      smul_mem' := fun c t p U s φ x => (p U s φ x).joint_filter ((height_data_distance U s).2 c) (by rw [Algebra.smul_def, mul_left_comm]) }
  by_contra no
  refine tr (isIntegral_of_smul_mem_submodule V (V.ne_bot_iff.2 ⟨t₀, fun U s φ x => ht₀ φ (x.imp_right And.right) U (height_data_distance U s), t0⟩)
    ((fg m).of_le fun t p => pu m t fun U s => (p U s 1 (.inl rfl)).joint_filter U.one_mem (by ring)) b fun t p U s φ x => ?_).isAlgebraic
  by_cases z : μ U = 0
  swap
  · exact (p U s φ x).joint_filter (hb U z) (mul_left_comm _ _ _)
  obtain rfl := x.resolve_right fun y => y.1 z
  by_cases t0 : t = 0
  · exact (p U s 1 x).joint_filter U.one_mem (by simp [t0])
  obtain ⟨O, rfl⟩ : ∃ O : {O ∈ 𝒢 | μ O = 0}, O.1 = U := ⟨⟨U, s, z⟩, rfl⟩
  have and_of_pred := fun g => divisibility_condition_valuation_characterization (m := m) (g := g) f height_function_diameter_properties_from_analyticity (height_data_distance _ s) (v O) (w O) z
  have le := (and_of_pred _).1 (p _ s 1 x)
  have pi_ne_zero_3 := (w O).1
  have n0 : 1 * t * u O (i O) ^ m ≠ 0 := mul_ne_zero (mul_ne_zero one_ne_zero t0) (pow_ne_zero _ pi_ne_zero_3)
  have ring_int_embedding : wronskian_det_derivation_valuation_bounds_6 D (u O) ^ m ≠ 0 := fun y => n0 (by simpa only [y, map_zero, le_zero_iff, map_eq_zero] using le)
  obtain ⟨j, moment_generating_function⟩ := power_2 (height_data_distance _ s) (w O) ((O.1.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ le zero_le))) (div_ne_zero n0 ring_int_embedding)
  have e0 : O.1.valuation (t / u O (i O) ^ j * u O (i O) ^ m) = O.1.valuation (wronskian_det_derivation_valuation_bounds_6 D (u O) ^ m) := by
    rw [show t / u O (i O) ^ j * u O (i O) ^ m = 1 * t * u O (i O) ^ m / wronskian_det_derivation_valuation_bounds_6 D (u O) ^ m / u O (i O) ^ j * wronskian_det_derivation_valuation_bounds_6 D (u O) ^ m by field_simp, map_mul, map_div₀, moment_generating_function, map_pow,
      div_self (pow_ne_zero _ ((map_ne_zero _).2 pi_ne_zero_3)), one_mul]
  have a0 := (and_of_pred _).2 e0.le
  have filtered_submodule_mul_bound : u O (i O) ∈ O.1 := (O.1.valuation_le_one_iff _).1 (w O).2.1.le
  rcases le_or_gt (C O) j with l | l
  · obtain ⟨j, rfl⟩ := exists_add_of_le l
    exact a0.joint_filter (mul_mem (c O) (pow_mem filtered_submodule_mul_bound j)) (by rw [smul_eq_mul]; field_simp; ring)
  refine (no ⟨O, u O, i O, A O, m, ρ O * (t / u O (i O) ^ j), m0, z, (n O).1, (n O).2.1, (n O).2.2, fun _ U o => ?_, by rw [mul_assoc, map_mul, r1, one_mul, e0, map_pow]⟩).elim
  obtain ⟨β, y, h_beta_3, eβ⟩ := height_attained (Subtype.val : A O → K) U
  rw [Subtype.range_val] at y
  have ψ := mem_image2_of_mem (f := fun (a : K) (c : ℕ) => a ^ e / u O (i O) ^ c) y (mem_Iio.2 l)
  refine height_growth_analytic.smul (h := β⁻¹ ^ e) (m_theorem m (ρ O * (β ^ e / u O (i O) ^ j) * t) (pu m _ fun U' s' => ?_) U o) (by rw [mul_one, map_pow, map_inv₀, eβ]) (by rw [inv_pow]; field_simp)
  by_cases z' : μ U' = 0
  swap
  · exact p U' s' _ (.inr ⟨z', h_mem_iunion O _ ψ⟩)
  by_cases q : (⟨U', s', z'⟩ : {O ∈ 𝒢 | μ O = 0}) = O
  · obtain rfl : U' = O.1 := congrArg Subtype.val q
    exact a0.joint_filter (mul_mem ((O.1.valuation_le_one_iff _).1 (r1 O).le) (pow_mem (y.elim (fun y => y ▸ O.1.one_mem) (a O β)) e)) (by ring)
  · have x : ρ O * (β ^ e / u O (i O) ^ j) ∈ U' := r2 O _ q _ ψ
    exact height_growth_analytic.joint_filter (g := 1 * t) (p U' s' 1 (.inl rfl)) x (by rw [one_mul])
end transcendence_main_conjectures.jacobian_transcendence.C
