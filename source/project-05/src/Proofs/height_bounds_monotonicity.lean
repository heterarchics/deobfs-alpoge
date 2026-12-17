module
public import Proofs.height_separation_lift

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField bounded_height_framework.V.algebraic_independence_bounding

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem second_difference_two_implies_shifted_squares_algebraic_height_bounds_2.mono (h : second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 b) (hb : b ≤ b') : second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 b' :=
  fun M hM => h M (hb.trans hM)

theorem no_perfect_power_values_mod_M_algebraic_height_bounds_2.mono (h : no_perfect_power_values_mod_M_algebraic_height_bounds_2 B) (hB : ∀ g, B g ≤ B' g) :
    no_perfect_power_values_mod_M_algebraic_height_bounds_2 B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2.mono (h : perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 B) (hB : ∀ g, B g ≤ B' g) :
    perfect_rth_power_implies_shifted_rth_power_algebraic_height_bounds_2 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem no_rational_square_values_mod_M_algebraic_height_bounds_2.mono (h : no_rational_square_values_mod_M_algebraic_height_bounds_2 B) (hB : ∀ g, B g ≤ B' g) : no_rational_square_values_mod_M_algebraic_height_bounds_2 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem no_nonsquare_rational_square_values_mod_M.mono (h : no_nonsquare_rational_square_values_mod_M B) (hB : ∀ g, B g ≤ B' g) :
    no_nonsquare_rational_square_values_mod_M B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem no_square_values_on_arithmetic_progression.mono (h : no_square_values_on_arithmetic_progression b) (hb : b ≤ b') :
    no_square_values_on_arithmetic_progression b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem orbit_prime_divisor_existence.mono (h : orbit_prime_divisor_existence F g b) (hb : b ≤ b') : orbit_prime_divisor_existence F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem orbit_prime_divisor_with_coprime.mono (h : orbit_prime_divisor_with_coprime F g b) (hb : b ≤ b') :
    orbit_prime_divisor_with_coprime F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem uniform_bound_orbit_prime.mono (h : uniform_bound_orbit_prime F B) (hB : ∀ g, B g ≤ B' g) :
    uniform_bound_orbit_prime F B' := fun g hg => (h g hg).mono (hB g)

theorem uniform_bound_orbit_prime_coprime.mono (h : uniform_bound_orbit_prime_coprime F B)
    (hB : ∀ g, B g ≤ B' g) : uniform_bound_orbit_prime_coprime F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem global_uniform_bound_algebraic_height_bounds_2.mono (h : global_uniform_bound_algebraic_height_bounds_2 B)
    (hB : ∀ g, B g ≤ B' g) : global_uniform_bound_algebraic_height_bounds_2 B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem integer_orbit_new_prime_divisor.mono (h : integer_orbit_new_prime_divisor B)
    (hB : ∀ g, B g ≤ B' g) : integer_orbit_new_prime_divisor B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem all_points_satisfy_pairwise_property.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : all_points_satisfy_pairwise_property b T p) (hb : b ≤ b') : all_points_satisfy_pairwise_property b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem bounded_function_crossing_bound.mono (h : bounded_function_crossing_bound B) (hB : ∀ g, B g ≤ B' g) : bounded_function_crossing_bound B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem sphere_covering_property.mono (h : sphere_covering_property B) (hB : ∀ g, B g ≤ B' g) :
    sphere_covering_property B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem grid_line_covering_with_exception.mono (h : grid_line_covering_with_exception B) (hB : ∀ g, B g ≤ B' g) :
    grid_line_covering_with_exception B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem grid_covering_finite_exception.mono (h : grid_covering_finite_exception B) (hB : ∀ g, B g ≤ B' g) :
    grid_covering_finite_exception B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem grid_covering_with_restricted_property.mono (h : grid_covering_with_restricted_property B) (hB : ∀ g, B g ≤ B' g) :
    grid_covering_with_restricted_property B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem grid_covering_or_cardinality_bound.mono (h : grid_covering_or_cardinality_bound B) (hB : ∀ g, B g ≤ B' g) :
    grid_covering_or_cardinality_bound B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem vanishing_polynomial_degree_bound.mono (h : vanishing_polynomial_degree_bound B) (hB : ∀ g, B g ≤ B' g) :
    vanishing_polynomial_degree_bound B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem dense_complement_property.mono (h : dense_complement_property B) (hB : ∀ g, B g ≤ B' g) :
    dense_complement_property B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem rational_distance_bounded_algebraic_dependence.mono (h : rational_distance_bounded_algebraic_dependence B) (hB : ∀ g, B g ≤ B' g) :
    rational_distance_bounded_algebraic_dependence B' :=
  fun g P h₁ h₂ x y h₃ => eval_vanishes_monotone (h g P h₁ h₂ x y h₃) (hB g)

theorem real_distance_rational_property_four_points.mono (h : real_distance_rational_property_four_points B) (hB : ∀ g, B g ≤ B' g) :
    real_distance_rational_property_four_points B' :=
  fun g P h₁ h₂ h₃ x y h₄ => eval_vanishes_monotone (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem unit_square_rational_distance_property.mono (h : unit_square_rational_distance_property b) (hb : b ≤ b') :
    unit_square_rational_distance_property b' :=
  fun x y h₁ h₂ h₃ h₄ => eval_vanishes_monotone (h x y h₁ h₂ h₃ h₄) hb

theorem computable_triple_to_quad {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem computable_sum_of_arity {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (computable_triple_to_quad hK)

theorem computable_mixed_arity_sum {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end valuation_height_bounds_4.algebraic_height_bounds
