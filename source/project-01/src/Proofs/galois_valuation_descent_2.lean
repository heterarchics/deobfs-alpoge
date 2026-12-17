import Proofs.transcendence_valuation_cover

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.W
open MvPolynomial IntermediateField reduction_valuation_roth Filter

def epsilon_closure {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure noetherian_condition {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : graded_system ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.is_pull_family y ∧ y ≠ 0 ∧ sqrt_eight_lambda_eta ℂ (ratio_in_field y) + 1 = S.n ∧ epsilon_closure (ratio_in_field y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.primrec_fst_of_tuple y
structure galois_setting where
  Ω : Type
  [subfield_gen : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  sigma_tendsto_at_top : Nonempty (noetherian_condition s d ⊤)
attribute [instance] galois_setting.subfield_gen galois_setting.alg galois_setting.acl
abbrev galois_setting.F (W : galois_setting) := IntermediateField ℂ W.Ω
abbrev galois_setting.V (W : galois_setting) := ValuationSubring W.Ω
abbrev height_axiom_structure := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : galois_setting} (h : height_axiom_structure) (O : W.V) (K T : W.F)
def equivariant_projection : Prop := epsilon_closure (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def specialized_dimension : ℕ := (Algebra.trdeg ℂ K).toNat
def has_nonvanishing_ratio {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ valuation_ideal_condition O (fun i => y i / y j) D
def data_structure_height_bounds_and_theta_series_approximation (j : ℕ) : Prop := ∀ (m : noetherian_condition W.s W.d K) D, has_nonvanishing_ratio O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def strong_nondegeneracy : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def approximation_property_galois_valuation_descent {K : W.F} (m : noetherian_condition W.s W.d K) : Prop := ∀ D, has_nonvanishing_ratio O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ witt_ideal ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.primrec_fst_of_tuple^[l] x) ≤ ε * m.S.d ^ l
def choice_admissibility : Prop := strong_nondegeneracy O ∧ ∀ (K : W.F) (m : noetherian_condition W.s W.d K), approximation_property_galois_valuation_descent h O m
def truncation_cone_approximation : Prop := ∃ j j', data_structure_height_bounds_and_theta_series_approximation O K j ∧ data_structure_height_bounds_and_theta_series_approximation O T j' ∧ j' + specialized_dimension K = j + specialized_dimension T
def immediate_successor : Prop := equivariant_projection K ∧ equivariant_projection T ∧ K < T ∧ ∀ K', equivariant_projection K' → K < K' → ¬ K' < T
def no_balanced_extension_below_T : Prop := ∀ K, equivariant_projection K → K < T → ¬ truncation_cone_approximation O K T
def splitting_condition_galois_valuation_descent {T : W.F} (m : noetherian_condition W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ ratio_in_field m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ has_nonvanishing_ratio V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ valuation_cover V (adjoin ℂ (ratio_in_field m.y)) (adjoin ℂ (ratio_in_field (σ ∘ m.y)))
def all_splitting_conditions : Prop := ∀ m : noetherian_condition W.s W.d T, splitting_condition_galois_valuation_descent K m
def fg_invariant_under_s (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def type_g : Prop := equivariant_projection K ∧ equivariant_projection T ∧ ∃ u ∉ K, T = epsilon_closure (insert u K) ∧ ∃ b, (∃ F, fg_invariant_under_s F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev equivariant_matrix := ∀ W : galois_setting, W.F → Prop
variable (H : equivariant_matrix) (h : height_axiom_structure)
def is_maximal_hereditary_subfield {W : galois_setting} (K T : W.F) : Prop := equivariant_projection K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def exists_reduction_family : Prop := ∀ (W : galois_setting) (K F : W.F) (b : ℕ), equivariant_projection K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, noetherian_condition W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : noetherian_condition W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (ratio_in_field m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, has_nonvanishing_ratio V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def bounded_isomorphism_conjecture : Prop := ∀ (W : galois_setting) (K T : W.F), equivariant_projection K → equivariant_projection T → (K < T → specialized_dimension K < specialized_dimension T) ∧ ∀ O, strong_nondegeneracy O → (∃! j, data_structure_height_bounds_and_theta_series_approximation O K j) ∧
  (K ≤ T → ∀ j j', data_structure_height_bounds_and_theta_series_approximation O K j → data_structure_height_bounds_and_theta_series_approximation O T j' → j ≤ j' ∧ j' + specialized_dimension K ≤ j + specialized_dimension T)
def hereditary_transfer_property : Prop := ∀ (W : galois_setting) (K T : W.F) (m : noetherian_condition W.s W.d T), equivariant_projection K → K ≤ T → splitting_condition_galois_valuation_descent K m → all_splitting_conditions K T
def countable_fields : Prop := ∀ W : galois_setting, {K : W.F | equivariant_projection K}.Countable
def existence_maximal_hereditary : Prop := ∀ (W : galois_setting) (T : W.F), equivariant_projection T → ∃ K, is_maximal_hereditary_subfield H K T
def hereditary_upward_closed : Prop := ∀ (W : galois_setting) (K T : W.F), H W K → type_g K T → H W T
def bottom_hereditary_and : Prop := ∀ W : galois_setting, H W ⊥ ∧ ∀ K, H W K → equivariant_projection K
def maximality_from_non_relation : Prop := ∀ (W : galois_setting) (K T : W.F), immediate_successor K T → ¬ all_splitting_conditions K T → (∀ K' ≤ T, H W K' → K' ≤ K) → type_g K T
def field_extension_with_valuation_identity : Prop := ∀ (W : galois_setting) (K T : W.F), type_g K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = epsilon_closure (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * value_group_of_family V ((W.s ^ b) ∘ a') * value_group_of_family V a ^ W.d ^ b = (V.valuation u * value_group_of_family V a') ^ W.d ^ b * value_group_of_family V ((W.s ^ b) ∘ a)
def local_meromorphic_solution : Prop := ∀ (W : galois_setting) (O : W.V) (T : W.F), choice_admissibility h O → equivariant_projection T → data_structure_height_bounds_and_theta_series_approximation O T 0 → specialized_dimension T = 0
def one_step_reduction : Prop := ∀ (W : galois_setting) (O : W.V) (K₀ K T : W.F), choice_admissibility h O → immediate_successor K T → is_maximal_hereditary_subfield H K₀ K → truncation_cone_approximation O K₀ K → no_balanced_extension_below_T O T → ¬ all_splitting_conditions K T
def valuation_property_by_invariant_n (n : ℕ) : Prop := ∀ (W : galois_setting) (O : W.V) (K₀ T : W.F), choice_admissibility h O → equivariant_projection T → specialized_dimension T = n → is_maximal_hereditary_subfield H K₀ T → truncation_cone_approximation O K₀ T
def non_splitting_chain : Prop := ∀ (W : galois_setting) (O : W.V) (K' K T : W.F), choice_admissibility h O → type_g K' K → type_g K T → truncation_cone_approximation O K' K → ¬ no_balanced_extension_below_T O T
def gl_valuation_lift : Prop := one_step_reduction H h → ∀ (W : galois_setting) (O : W.V) (K' K T : W.F), (∀ n < specialized_dimension T, valuation_property_by_invariant_n H h n) → choice_admissibility h O → immediate_successor K' K → all_splitting_conditions K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → type_g K T → truncation_cone_approximation O K' K → ¬ no_balanced_extension_below_T O T

section join
variable {H h} (lattice_span : bounded_isomorphism_conjecture) {W : galois_setting} {O : W.V} (o : strong_nondegeneracy O)
include lattice_span
theorem exists_extension_below {K T : W.F} (k : equivariant_projection K) (t : equivariant_projection T) (l : K < T) : ∃ K', K ≤ K' ∧ immediate_successor K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (specialized_dimension '' {K' | equivariant_projection K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (specialized_dimension T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (lattice_span W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((lattice_span W K' x a p).1 q)⟩
include o
theorem truncation_cone_approximation.trans {A B C : W.F} (b : equivariant_projection B) : truncation_cone_approximation O A B → truncation_cone_approximation O B C → truncation_cone_approximation O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((lattice_span W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem truncation_cone_approximation.up {A B C : W.F} (a : equivariant_projection A) (b : equivariant_projection B) (c : equivariant_projection C) (a_anticommutes_with_b : A ≤ B) (span_2 : B ≤ C) : truncation_cone_approximation O A C → truncation_cone_approximation O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((lattice_span W B B b b).2 O o).1.exists
  have := ((lattice_span W A B a b).2 O o).2 a_anticommutes_with_b i j p q
  have := ((lattice_span W B C b c).2 O o).2 span_2 j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem from_avg (lattice_span : bounded_isomorphism_conjecture) (pattern_combine_with_sequence : existence_maximal_hereditary H) (iterated_power_tower_bounded_height_finiteness : hereditary_upward_closed H) (g : maximality_from_non_relation H) (st : one_step_reduction H h) (iterated_ackermann_bound_galois_descent_iterated_bounds : non_splitting_chain h) (h_bound_le_threshold : gl_valuation_lift H h) (n : ℕ) : valuation_property_by_invariant_n H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T sum_is_type_fn t rfl ⟨var_index_eq, le, h0, max_valuation⟩
  by_cases u : no_balanced_extension_below_T O T
  swap
  · simp only [no_balanced_extension_below_T, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := pattern_combine_with_sequence W K k
    exact ((ih _ ((lattice_span W K T k t).1 l) W O K₁ K sum_is_type_fn k rfl q).trans lattice_span sum_is_type_fn.1 k s).up lattice_span sum_is_type_fn.1 q.1 var_index_eq t
      (max_valuation _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((lattice_span W K₀ K₀ t t).2 O sum_is_type_fn.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := exists_extension_below lattice_span var_index_eq t lt
  have q : is_maximal_hereditary_subfield H K₀ K := ⟨var_index_eq, l, h0, fun x a b => max_valuation x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((lattice_span W K T m.1 t).1 m.2.2.1) W O K₀ K sum_is_type_fn m.1 rfl q
  have block_map := g W K T m (st W O K₀ K T sum_is_type_fn m q s u) fun x a b => (max_valuation x a b).trans l
  rcases l.eq_or_lt with rfl | valuation_lt_of_unit_mul
  · exact absurd (max_valuation T le_rfl (iterated_power_tower_bounded_height_finiteness W _ T h0 block_map)) lt.not_ge
  obtain ⟨K', l', m'⟩ := exists_extension_below lattice_span var_index_eq m.1 valuation_lt_of_unit_mul
  have s' := s.up lattice_span sum_is_type_fn.1 var_index_eq m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : all_splitting_conditions K' K
  · exact absurd u (h_bound_le_threshold st W O K' K T ih sum_is_type_fn m' r hh block_map s')
  · exact absurd u (iterated_ackermann_bound_galois_descent_iterated_bounds W O K' K T sum_is_type_fn (g W K' K m' r hh) block_map s')

end analytic_box_measure_dynamics.W
