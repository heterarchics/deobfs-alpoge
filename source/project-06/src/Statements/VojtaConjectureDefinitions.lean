import Statements.VojtaConjecture
import Proofs.transcendence_height_bounds_2

noncomputable section

set_option smartUnfolding false in
theorem variety_bridge_conversions.tower_eq_ref : @VojtaConjecture.AbcStatement.tower = @diophantine_approximation_height_bounds.sub_fin_succ := rfl

theorem variety_bridge_conversions.five_exponentials_eq_ref : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @bounded_height_framework.V.height_bound_roth_theorem.threshold_function_def := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials bounded_height_framework.V.height_bound_roth_theorem.threshold_function_def
  rw [variety_bridge_conversions.tower_eq_ref]

theorem variety_bridge_conversions.three_fold_eq_ref : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @bounded_height_framework.V.height_bound_roth_theorem.tower_degree_parameter := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold bounded_height_framework.V.height_bound_roth_theorem.tower_degree_parameter
  rw [variety_bridge_conversions.tower_eq_ref]

set_option smartUnfolding false in
theorem variety_bridge_conversions.definitions_eq_ref :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.has_small_degree_annihilator ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.bounded_height_framework.V.algebraic_independence_bounding.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_function_field_element.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.bounded_height_framework.distance_completeness.theory_with_continuous_lub ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.bounded_height_framework.distance_completeness.theory_with_continuous_lub.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.bounded_height_framework.distance_completeness.theory_with_continuous_lub.local_height_weight ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.bounded_height_framework.distance_completeness.theory_with_continuous_lub.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.bounded_height_framework.distance_completeness.theory_with_continuous_lub.place_compatible ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.bounded_height_framework.distance_completeness.minimal_generators_mod_sq ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.bounded_height_framework.distance_completeness.formally_smooth_adic_condition ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.bounded_height_framework.distance_completeness.factorial_as_positive_nat_valuation_wronskian_derivation_main ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.bounded_height_framework.transcendence_height_bound_framework.error_budget_transcendence_height_bound_framework ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.bounded_height_framework.transcendence_height_bound_framework.normalized_log_discriminant_transcendence_height_bound_framework :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace variety_bridge_conversions.concrete_abstract_variety_bridge

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.bounded_height_framework.distance_completeness.smooth_proper_scheme_over_field k :=
  @_root_.bounded_height_framework.distance_completeness.smooth_proper_scheme_over_field.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).pointed_stalk_hom F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def point_to_local_hom {F : Type} [Field F] [Algebra k F] (P : (var V).pointed_stalk_hom F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def eqn_to_divisor (D : V.Divisor) : (var V).divisor_data := ⟨D.eqn, D.locally⟩

def log_house (l : V.LocalHeight) : (var V).real_valued_invariant := fun F _ _ _ P w => l F (point_to_local_hom P) w

def atlas_from_cover [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).covering_data_divisor_valuation_covering_data q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).covering_data_divisor_valuation_covering_data q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.variable_inclusion_map_substitution_polynomial_construction, 𝒜.ne_zero, 𝒜.unit_ratio_nonvanishing, 𝒜.independent⟩

def tower_data_to_abstract [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) g :=
  ⟨Δ.q, Δ.s, atlas_from_cover Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def tower_data_to_bounds [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem weil_function_preserved {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (eqn_to_divisor D).bounded_height_function (log_house l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (point_to_local_hom P) w⟩

theorem modulus_from_tower_bounds [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (tower_data_to_abstract Δ).is_scaled_eisenstein_pair e ε (log_house lK) (log_house lD) (log_house lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (point_to_local_hom P) w i, fun F _ _ _ P w i => h.2.1 F (point_to_local_hom P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (point_to_local_hom P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (point_to_local_hom P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (tower_data_to_abstract Δ).is_scaled_eisenstein_pair e ε (log_house lK) (log_house lD) (log_house lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem explicit_implies_vojta_explicit {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.bounded_height_framework.transcendence_height_bound_framework.height_bound_theorem_statement G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_delta_3⟩⟩, h⟩ := H k (var V) (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) hK hD hA
  refine ⟨⟨g₀, ⟨tower_data_to_bounds h_delta_3⟩⟩, fun g Δ => ⟨(h g (tower_data_to_abstract Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (tower_data_to_abstract Δ)).2 ε hε (log_house lK) (log_house lD) (log_house lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (modulus_from_tower_bounds hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.bounded_height_framework.transcendence_height_bound_framework.uniform_bounded_height_approximation_transcendence_height_bound_framework_3) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, derivation_pair_in_closure, total_scale, h2⟩ := H k (var V) (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, derivation_pair_in_closure, total_scale, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, parameter_y_at_least_one, y2, h3⟩ := h1 r
    refine ⟨Y, parameter_y_at_least_one, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (log_house lK) (log_house lD) (log_house lA) (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (log_house lK) (log_house lD) (log_house lA) (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end variety_bridge_conversions.concrete_abstract_variety_bridge

namespace variety_bridge_conversions.abstract_concrete_variety_bridge

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.bounded_height_framework.distance_completeness.smooth_proper_scheme_over_field k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.bounded_height_framework.distance_completeness.smooth_proper_scheme_over_field k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.pointed_stalk_hom F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def point_to_local_hom {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.pointed_stalk_hom F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def eqn_to_divisor (D : V.divisor_data) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def log_house (l : V.real_valued_invariant) : (var V).LocalHeight := fun F _ _ _ P w => l F (point_to_local_hom P) w

def atlas_from_cover [NumberField k] {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.variable_inclusion_map_substitution_polynomial_construction, 𝒜.ne_zero, 𝒜.unit_ratio_nonvanishing, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.covering_data_divisor_valuation_covering_data q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def tower_data_to_abstract [NumberField k] {K D A : V.divisor_data} {g : ℕ} (Δ : _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) g :=
  ⟨Δ.q, Δ.s, atlas_from_cover Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def tower_data_to_bounds [NumberField k] {K D A : V.divisor_data} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) g) :
    _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem weil_function_preserved {D : V.divisor_data} {l : V.real_valued_invariant} (h : D.bounded_height_function l) : (eqn_to_divisor D).IsWeilFunction (log_house l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (point_to_local_hom P) w⟩

theorem modulus_from_tower_bounds [NumberField k] {K D A : V.divisor_data} {g : ℕ} {Δ : _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.real_valued_invariant} {N : ℕ+}
    (h : Δ.is_scaled_eisenstein_pair e ε lK lD lA N) : (tower_data_to_abstract Δ).IsModulus e ε (log_house lK) (log_house lD) (log_house lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (point_to_local_hom P) w i, fun F _ _ _ P w i => h.2.1 F (point_to_local_hom P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (point_to_local_hom P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (point_to_local_hom P) hP⟩

theorem modOf [NumberField k] {K D A : V.divisor_data} {g : ℕ} {Δ : _root_.bounded_height_framework.transcendence_height_bound_framework.atlas_data_structure K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.real_valued_invariant} {N : ℕ+}
    (h : (tower_data_to_abstract Δ).IsModulus e ε (log_house lK) (log_house lD) (log_house lA) N) : Δ.is_scaled_eisenstein_pair e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem explicit_implies_vojta_explicit {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.bounded_height_framework.transcendence_height_bound_framework.height_bound_theorem_statement G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_delta_3⟩⟩, h⟩ := H k (var V) (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) hK hD hA
  refine ⟨⟨g₀, ⟨tower_data_to_bounds h_delta_3⟩⟩, fun g Δ => ⟨(h g (tower_data_to_abstract Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (tower_data_to_abstract Δ)).2 ε hε (log_house lK) (log_house lD) (log_house lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (modulus_from_tower_bounds hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.bounded_height_framework.transcendence_height_bound_framework.uniform_bounded_height_approximation_transcendence_height_bound_framework_3 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, derivation_pair_in_closure, total_scale, h2⟩ := H k (var V) (eqn_to_divisor K) (eqn_to_divisor D) (eqn_to_divisor A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, derivation_pair_in_closure, total_scale, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, parameter_y_at_least_one, y2, h3⟩ := h1 r
    refine ⟨Y, parameter_y_at_least_one, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (log_house lK) (log_house lD) (log_house lA) (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (log_house lK) (log_house lD) (log_house lA) (weil_function_preserved a) (weil_function_preserved b) (weil_function_preserved c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end variety_bridge_conversions.abstract_concrete_variety_bridge

theorem variety_bridge_conversions.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, variety_bridge_conversions.abstract_concrete_variety_bridge.var (variety_bridge_conversions.concrete_abstract_variety_bridge.var V) = V) ∧
    (∀ V : _root_.bounded_height_framework.distance_completeness.smooth_proper_scheme_over_field k, variety_bridge_conversions.concrete_abstract_variety_bridge.var (variety_bridge_conversions.abstract_concrete_variety_bridge.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem variety_bridge_conversions.iff : VojtaConjecture.Statement ↔
    (type_of% @bounded_height_framework.transcendence_height_bound_framework.specific_growth_condition_holds) ∧ (type_of% @bounded_height_framework.transcendence_height_bound_framework.uniform_bounded_height_approximation_transcendence_height_bound_framework_2) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [variety_bridge_conversions.five_exponentials_eq_ref, variety_bridge_conversions.three_fold_eq_ref]
  exact ⟨fun h => ⟨variety_bridge_conversions.abstract_concrete_variety_bridge.explicit_implies_vojta_explicit h.1, variety_bridge_conversions.abstract_concrete_variety_bridge.both h.2⟩,
    fun h => ⟨variety_bridge_conversions.concrete_abstract_variety_bridge.explicit_implies_vojta_explicit h.1, variety_bridge_conversions.concrete_abstract_variety_bridge.both h.2⟩⟩

end
