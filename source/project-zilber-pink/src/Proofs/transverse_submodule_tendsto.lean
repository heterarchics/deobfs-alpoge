module
public import Proofs.submodule_lattice_relations

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure field_structure_field_valuation_galois (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.is_admissible_sub (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.is_admissible_sub (u' κ)
  u_range_countable : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], stable_under_scalars T ω (u κ)
  stable_under_scalars_2 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], stable_under_scalars T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), subobject_map_matrix T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.rank_in_subset (u κ) = f * Fintype.card κ

namespace field_structure_field_valuation_galois
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (B : field_structure_field_valuation_galois T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def monotone_predicate_le (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) atTop (𝓝 0)

theorem u_is_closed : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem u_prime_is_closed : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem scaled_submodules_disjoint (a b : ℝ) : T.nat_poly_bound_growth_bound_predicates a (B.u κ) ⊓ T.nat_poly_bound_growth_bound_predicates b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.nat_poly_bound_growth_bound_predicates a (B.u κ) ⊓ T.nat_poly_bound_growth_bound_predicates b (B.u' κ) ≤ T.nat_poly_bound_growth_bound_predicates (min a b) (B.u κ) ⊓ T.nat_poly_bound_growth_bound_predicates (min a b) (B.u' κ) :=
        inf_le_inf (ring_like_structure_on_relation.antitone_in_time (min_le_left a b) B.u_is_closed) (ring_like_structure_on_relation.antitone_in_time (min_le_right a b) B.u_prime_is_closed)
    _ = ⊥ := by rw [← ring_like_structure_on_relation.inf_shift_lift_convexity _ B.u_is_closed B.u_prime_is_closed, B.inf, ring_like_structure_on_relation.shift_preserves_bot]

theorem monotone_predicate_le.mono {S S' : T.Sub (κ × D)} (h : B.monotone_predicate_le S) (le : S' ≤ S) : B.monotone_predicate_le S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => rel_mono_left_field_valuation_galois le _)

theorem monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 {S S' : T.Sub (κ × D)} (h : B.monotone_predicate_le S) (h' : B.monotone_predicate_le S') : B.monotone_predicate_le (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => rel_sup_left_subadditive _ _ _)

theorem u_is_transverse : B.monotone_predicate_le (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.rel_zero_of_le ?_).symm
  calc B.u κ = T.nat_poly_bound_growth_bound_predicates 0 (B.u κ) := (ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity B.u_is_closed).symm
    _ ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ) := ring_like_structure_on_relation.antitone_in_time (by linarith) B.u_is_closed

theorem bot_is_transverse : B.monotone_predicate_le (⊥ : T.Sub (κ × D)) := monotone_predicate_le.mono B (u_is_transverse B) bot_le

theorem monotone_predicate_le.nat_poly_bound_growth_bound_predicates {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.monotone_predicate_le S) (r : ℝ) : B.monotone_predicate_le (T.nat_poly_bound_growth_bound_predicates r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.nat_poly_bound_growth_bound_predicates (-(φ + r)) (B.u κ)) = T.rel (T.nat_poly_bound_growth_bound_predicates r S) (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))
  rw [← ring_like_structure_on_relation.rel_scaled_by_t r hS (T.power_in_span _ _ B.u_is_closed), ← ring_like_structure_on_relation.add_apply_2 r _ B.u_is_closed, show r + -(φ + r) = -φ by ring]

theorem transverse_inf_u_prime_bot {S : T.Sub (κ × D)} (h : B.monotone_predicate_le S) (ψ : ℝ) : S ⊓ T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := fun φ => by
    have one_point_weighted_sum_probabilistic_independence_bounds : Z ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ) ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ) ⊓ T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.scaled_submodules_disjoint _ _
    calc T.rel Z ⊥ = T.rel Z (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := by rw [← one_point_weighted_sum_probabilistic_independence_bounds, T.rel_inf_eq_rel]
      _ ≤ _ := rel_mono_left_field_valuation_galois inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem transverse_sup_rel_preserved {S S' : T.Sub (κ × D)} (h : B.monotone_predicate_le S) (h' : B.monotone_predicate_le S') (ψ : ℝ) :
    T.rel (S ⊔ T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ)) (S' ⊔ T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ)) = T.rel S S' := by
  set V := T.nat_poly_bound_growth_bound_predicates ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := modular_law_sub V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := transverse_inf_u_prime_bot B (monotone_predicate_le.height_sup_le_bounded_arithmetic_instances_3 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [rel_sup_left_absorb S (le_sup_right : V ≤ S' ⊔ V), ← T.rel_inf_eq_rel S (S' ⊔ V), hW, T.rel_inf_eq_rel]

theorem monotone_predicate_le.graph_is_open {S : T.Sub (κ × D)} (h : B.monotone_predicate_le S) (t : Matrix κ' κ O) : B.monotone_predicate_le (subobject_map_matrix T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : subobject_map_matrix T ω t (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ') := by
    unfold subobject_map_matrix
    rw [← ring_like_structure_on_relation.phi_map_matrix_commutes _ _ B.u_is_closed]
    exact (ring_like_structure_on_relation.strict_mono_iff _ (T.map_preserves _ _ B.u_is_closed) B.u_is_closed).2 (B.op t)
  calc T.rel (subobject_map_matrix T ω t S) (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ')) ≤ T.rel (subobject_map_matrix T ω t S) (subobject_map_matrix T ω t (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ))) :=
        rel_anti_right_field_valuation_galois _ hle
    _ ≤ T.rel S (T.nat_poly_bound_growth_bound_predicates (-φ) (B.u κ)) := distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _

theorem smul_pow_decomposition (r : ℝ) : T.nat_poly_bound_growth_bound_predicates r (T.o.pow (κ × D)) = T.nat_poly_bound_growth_bound_predicates r (B.u κ) ⊔ T.nat_poly_bound_growth_bound_predicates r (B.u' κ) := by
  rw [← ring_like_structure_on_relation.sup_shift_lift_convexity _ B.u_is_closed B.u_prime_is_closed, B.sup]

end field_structure_field_valuation_galois

theorem smul_preserved {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : stable_under_scalars T ω S) (r : ℝ) : stable_under_scalars T ω (T.nat_poly_bound_growth_bound_predicates r S) := fun a => by
  unfold scalar_matrix_subobject_map subobject_map_matrix at *
  rw [← ring_like_structure_on_relation.phi_map_matrix_commutes _ _ hS]
  exact (ring_like_structure_on_relation.strict_mono_iff _ (T.map_preserves _ _ hS) hS).2 (h a)

end additive_combinatorics_sieve.Field
