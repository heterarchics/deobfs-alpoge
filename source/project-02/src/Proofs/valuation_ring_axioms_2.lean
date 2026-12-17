import Proofs.derivation_valuation_properties
import Proofs.valuation_bounded_modules
import Proofs.valuation_norm_multiplicative
import Proofs.intermediate_field_express

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def gen_inclusion {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def integral_closure_gen_valuation_ring_axioms (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def is_unit_in_subring_valuation_ring_axioms (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def weighted_homogeneous_support_condition (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def row_op_closed_property (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def metric_extension_exists (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure lifted_valuation : Type where
  V : ValuationSubring L
  above : weighted_homogeneous_support_condition W V
  sigma_tendsto_at_top : ∃ x, row_op_closed_property K V x

namespace lifted_valuation
variable {W} (V : lifted_valuation L W)

abbrev residue_field_of_lift : Type := ResidueField V.V

def hahn_series_algebra_map_eventual_arithmetic_properties : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.hahn_series_algebra_map_eventual_arithmetic_properties := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.residue_field_of_lift := (ResidueField.map V.hahn_series_algebra_map_eventual_arithmetic_properties).toAlgebra

def subgroup_map (x : L) : V.residue_field_of_lift := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := genus_2 (ResidueField W) V.residue_field_of_lift

end lifted_valuation

variable (L) in
abbrev tower_solution : Type := Σ V : lifted_valuation L W, place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift

def relevant_valuations_set (f : L) : Set (lifted_valuation L W) := {V | row_op_closed_property K V.V f}

def core_K_indexed (Q : place_type_measure_minkowski_constructions K L) : ValuationSubring L := metric_extension_exists {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def center_subring (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ}

variable {W}

def tower_solution.ring (b : tower_solution L W) : ValuationSubring L := metric_extension_exists {x | x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1}

def tower_solution.center_subring (b : tower_solution L W) (f : L) : Subring L := filter_structure_shift_lift_convexity.center_subring W f b.ring

variable (W) in
structure counting_bound_axioms (f : L) {m : ℕ} (Q : Fin m → place_type_measure_minkowski_constructions K L) : Type where
  N : Finset (tower_solution L W)
  log_val_sum_bound : Fin m → tower_solution L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ relevant_valuations_set W f
  log_sum_in_factorization : ∀ j, (log_val_sum_bound j).1 ∈ relevant_valuations_set W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.center_subring f = b.center_subring f
  off : ∀ j, log_val_sum_bound j ∉ N
  inj : Function.Injective log_val_sum_bound
  centre : ∀ j, (log_val_sum_bound j).center_subring f = center_subring W f (core_K_indexed W (Q j))
  count : 2 * (genus_2 K L : ℤ) - 2 ≤ ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) + N.card

namespace counting_bound_axioms
variable {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

def count_in_N (V : lifted_valuation L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def total_count (V : lifted_valuation L W) : ℤ := ν.count_in_N V + (Finset.univ.filter fun j => (ν.log_val_sum_bound j).1 = V).card

def patching_data_valuation_ring_core : Prop := ∀ V ∈ relevant_valuations_set W f, 0 < 2 * V.g - 2 + ν.total_count V

def finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.log_val_sum_bound → ∃ a : K, W.valuation a = 1 ∧
  b.2.to_fin_conversion (b.1.subgroup_map (f - algebraMap K L a)) = 1) ∧ ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → |b.2.to_fin_conversion (b.1.subgroup_map f)| ≤ 1

end counting_bound_axioms

variable (W) in
structure tangent_data (f : L) : Type where
  t : Subring L → L
  D : valuation_finsupp_type K L
  E : ∀ V : lifted_valuation L W, valuation_finsupp_type (ResidueField W) V.residue_field_of_lift
  unit : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.1.V.valuation (t (b.center_subring f)) = 1
  lifted_polynomial : ∀ Q, D Q = -Q.to_fin_conversion (t (center_subring W f (core_K_indexed W Q)))
  closed : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → E b.1 b.2 = -b.2.to_fin_conversion (b.1.subgroup_map (t (b.center_subring f)))

def tangent_data.consistency {f : L} (c : tangent_data W f) (y : ∀ V : lifted_valuation L W, V.residue_field_of_lift) : Prop := (∀ V ∈ relevant_valuations_set W f, y V ∈ bounded_element_submodule (c.E V)) ∧
  ∀ b b' : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b'.1 ∈ relevant_valuations_set W f → b.center_subring f = b'.center_subring f →
    b.2.ev (y b.1 / b.1.subgroup_map (c.t (b.center_subring f))) = b'.2.ev (y b'.1 / b'.1.subgroup_map (c.t (b'.center_subring f)))

def derivative_monomial_map (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def h_and_x4_coprime (G : K[X][Y]) : K[X][Y] := derivative_monomial_map (derivative_monomial_map G) * derivative (derivative G) - derivative_monomial_map (derivative G) ^ 2

variable (K L) in
structure reduction_problem_data (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  log_val_sum_bound : Option (Fin m)

namespace reduction_problem_data
variable {m : ℕ} (c : reduction_problem_data K L m) (R : Subring K) (Q : Fin m → place_type_measure_minkowski_constructions K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def denominator_2 : L := c.log_val_sum_bound.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def log_of_bounded (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.denominator_2 Q)

structure good_function_structure_probabilistic_independence_bounds : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({derivative_monomial_map c.G, derivative c.G, h_and_x4_coprime c.G} : Set K[X][Y]), is_unit_in_subring_valuation_ring_axioms (c.ring R) (c.val p)
  off : ∀ j, c.log_val_sum_bound ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.log_val_sum_bound = some j → is_unit_in_subring_valuation_ring_axioms (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.denominator_2 Q ∈ c.ring R

def coprime_condition : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (derivative_monomial_map c.G) + β * c.val (derivative c.G) = 1

end reduction_problem_data

def span_over_subring (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def trace_represented_by_polynomial (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure geometric_setup_linear_recurrence_and_polynomial_bounds (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  torsor_construction : Bool → Finset (reduction_problem_data K L m)

namespace geometric_setup_linear_recurrence_and_polynomial_bounds
variable {m : ℕ} (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) (R : Subring K) (Q : Fin m → place_type_measure_minkowski_constructions K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure good_function_structure_probabilistic_independence_bounds (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, derivation_valuation_condition_valuation_derivation_degree d C → Submodule.span K (Set.range Δ.e) = bounded_element_submodule (k • (C + ∑ j, scaled_y0 (Q j)))
  mem : ∀ b, span_over_subring R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ integral_closure_gen_valuation_ring_axioms R (Δ.φ b)
  normal : ∀ b, integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  local_deriv_bound : ∀ b, ∀ c ∈ Δ.torsor_construction b, c.φ = Δ.φ b ∧ c.good_function_structure_probabilistic_independence_bounds R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    is_unit_in_subring_valuation_ring_axioms (c.ring R) (Δ.u b / c.log_of_bounded Q d ^ k)
  cover : ∀ b, ∃ β : reduction_problem_data K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.torsor_construction b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', trace_represented_by_polynomial (Δ.φ b) (β a * β a') (p a a')) ∧ is_unit_in_subring_valuation_ring_axioms R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', trace_represented_by_polynomial Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ is_unit_in_subring_valuation_ring_axioms R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end geometric_setup_linear_recurrence_and_polynomial_bounds

def witt_bilinear_form {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure extended_polynomial_valuation_conditions {m : ℕ} (Q : Fin m → place_type_measure_minkowski_constructions K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → geometric_setup_linear_recurrence_and_polynomial_bounds K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, witt_bilinear_form ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).good_function_structure_probabilistic_independence_bounds (witt_bilinear_form ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ witt_bilinear_form ρ j ∧
    (∀ i, span_over_subring (witt_bilinear_form ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, span_over_subring (witt_bilinear_form ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end bounded_height_framework.filter_structure_shift_lift_convexity
