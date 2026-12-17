module
public import Proofs.discriminant_linear_polynomial
public import Proofs.cone_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section entropy_method_data

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev index_type_full_gaussian_theta_transformations := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev index_type_reduced := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev height_bound_roth_theorem := (Bool × index_type_full_gaussian_theta_transformations 𝒞 d₀ d') ⊕ index_type_reduced d₀ d' ⊕ Fin 6

end entropy_method_data

namespace height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : height_bound_roth_theorem 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def index_d0_inj (c : Bool) (k : Fin d₀) : height_bound_roth_theorem 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def index_d1_inj (c : Bool) (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def index_d2_inj (c : Bool) (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def inject_theta_fin_d0 (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def inject_eta_fin_dprime (c : Bool) (j : 𝒞.η) (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def inject_fin_dprime (c : Bool) (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def inject_phi_fin_dprime (c : Bool) (f : 𝒞.Φ) (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def inject_unit : height_bound_roth_theorem 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def inject_fin_dprime_left (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def inject_fin_dprime_right (k : Fin d') : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def inject_fin_d0 (k : Fin d₀) : height_bound_roth_theorem 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def inject_fin_six (i : Fin 6) : height_bound_roth_theorem 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def matches_bool_inl (c : Bool) : height_bound_roth_theorem 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def matches_bool_top (c : Bool) : height_bound_roth_theorem 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def is_fin_dprime_subcase : height_bound_roth_theorem 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [matches_bool_inl] <;> infer_instance
instance (c : Bool) : DecidablePred (matches_bool_top (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [matches_bool_top] <;> infer_instance
instance : DecidablePred (is_fin_dprime_subcase (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [is_fin_dprime_subcase] <;> infer_instance

end height_bound_roth_theorem

section h_section_3

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def weighted_sum_of_finsupp_gaussian_theta_transformations (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def shift_degree_to_sup_n (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) -
    weighted_sum_of_finsupp_gaussian_theta_transformations T m)) (E.coeff m)

def mv_bounded_trunc (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m)) (E.coeff m)

end h_section_3

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open height_bound_roth_theorem

abbrev base_ring_multivariate_polynomial := MvPolynomial (height_bound_roth_theorem 𝒞 d₀ d') ℤ

def Cone.noetherian_basis : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def monic_polynomial_degree_d0 (c : Bool) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (index_d0_inj c k)) * Polynomial.X ^ (k : ℕ)

def monic_polynomial_degree_dprime (c : Bool) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (index_d1_inj c k)) * Polynomial.X ^ (k : ℕ)

def poly_from_coefficients_gaussian_theta_transformations (v : Fin d' → base_ring_multivariate_polynomial 𝒞 d₀ d') : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def poly_from_X_values (c : Bool) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  poly_from_coefficients_gaussian_theta_transformations fun k => X (index_d2_inj c k)

def poly_eval_in_base (c : Bool) (v : Fin d₀ → base_ring_multivariate_polynomial 𝒞 d₀ d') : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * poly_from_X_values c ^ (k : ℕ)

def evaluation_pair (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  Sum.elim (fun a => poly_eval_in_base c fun k => X (inject_theta_fin_d0 c a k))
    fun j => poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_eta_fin_dprime c j k)

def poly_from_X_values_c (c : Bool) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_fin_dprime c k)

def poly_from_phi (c : Bool) (f : 𝒞.Φ) : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_phi_fin_dprime c f k)

def poly_from_fixed_values : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') := poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_fin_dprime_left k)

def poly_from_other_fixed_values : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') := poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_fin_dprime_right k)

def poly_eval_true_fixed : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') := poly_eval_in_base true fun k => X (inject_fin_d0 k)

def extract_coefficients_gaussian_theta_transformations (c : Bool) (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) : Fin d' → base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  remainder_coeff_vector (monic_polynomial_degree_dprime c) d' h

def lift_element_gaussian_theta_transformations (E : base_ring_multivariate_polynomial 𝒞 d₀ d') : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  shift_degree_to_sup_n (matches_bool_inl true) (den true)
    (shift_degree_to_sup_n (matches_bool_inl false) (den false) (shift_degree_to_sup_n is_fin_dprime_subcase inject_unit E))

variable (𝒞 d₀ d')

abbrev index_type_A := Fin d' ⊕ ({G // G ∈ 𝒞.noetherian_basis} × Fin d') ⊕ Fin d'

abbrev index_type_B := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev index_type_combined := (Bool × index_type_A 𝒞 d') ⊕ index_type_B 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def gen_family_A (g : ℕ) (c : Bool) : index_type_A 𝒞 d' → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | Sum.inl k => extract_coefficients_gaussian_theta_transformations c ((monic_polynomial_degree_d0 c).comp (poly_from_X_values c)) k
  | Sum.inr (Sum.inl (G, k)) => extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair c) G.1) k
  | Sum.inr (Sum.inr k) => extract_coefficients_gaussian_theta_transformations c
      (∑ f, poly_from_phi c f * aeval (evaluation_pair c) (𝒞.W f) ^ g - poly_from_X_values_c c ^ g) k

def gen_family_B : index_type_B 𝒞 d' → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | Sum.inl k => extract_coefficients_gaussian_theta_transformations true ((monic_polynomial_degree_dprime false).comp poly_from_fixed_values) k
  | Sum.inr (Sum.inl k) => extract_coefficients_gaussian_theta_transformations true (poly_from_other_fixed_values.comp poly_from_fixed_values - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => extract_coefficients_gaussian_theta_transformations true
      ((evaluation_pair false v).comp poly_from_fixed_values - poly_eval_true_fixed ^ 𝒞.action_2 v * evaluation_pair true v) k

def gen_derivative_power (g a : ℕ) (c : Bool) : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  discriminant_of_polynomial (monic_polynomial_degree_dprime c) d'
    (((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp (poly_from_X_values c) * poly_from_X_values_c c) ^ (g * a))

def gen_base_element : base_ring_multivariate_polynomial 𝒞 d₀ d' := discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' poly_eval_true_fixed

def exponent_formula_gaussian_theta_transformations (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def max_degree_under_predicate {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)

def combine_with_max_degree (E E' : base_ring_multivariate_polynomial 𝒞 d₀ d') : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  mv_bounded_trunc is_fin_dprime_subcase inject_unit
    (max (max_degree_under_predicate is_fin_dprime_subcase E) (max_degree_under_predicate is_fin_dprime_subcase E'))
    (mv_bounded_trunc (matches_bool_inl false) (den false)
      (max (max_degree_under_predicate (matches_bool_inl false) E) (max_degree_under_predicate (matches_bool_inl false) E'))
      (mv_bounded_trunc (matches_bool_inl true) (den true)
        (max (max_degree_under_predicate (matches_bool_inl true) E) (max_degree_under_predicate (matches_bool_inl true) E'))
        E))

def element_positive_exponent (g e a a' : ℕ) : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  X (den true) ^ a' * gen_derivative_power g a true * gen_base_element ^ (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat

def element_negative_exponent (g e a a' : ℕ) : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  X (den false) ^ a' * gen_derivative_power g a false * gen_base_element ^ (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat

def relation_family (g e a a' : ℕ) : Fin 3 → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | 0 => X (inject_fin_six 0) * combine_with_max_degree (element_negative_exponent g e a a') (element_positive_exponent g e a a') -
      X (inject_fin_six 1) * combine_with_max_degree (element_positive_exponent g e a a') (element_negative_exponent g e a a')
  | 1 => X (inject_fin_six 0) - X (inject_fin_six 2) * X (inject_fin_six 3)
  | 2 => X (inject_fin_six 4) * X (inject_fin_six 1) + X (inject_fin_six 5) * X (inject_fin_six 2) - 1

def all_generators_lifted (g e a a' : ℕ) : index_type_combined 𝒞 d' → base_ring_multivariate_polynomial 𝒞 d₀ d'
  | Sum.inl (c, i) => lift_element_gaussian_theta_transformations (gen_family_A g c i)
  | Sum.inr (Sum.inl i) => lift_element_gaussian_theta_transformations (gen_family_B i)
  | Sum.inr (Sum.inr i) => relation_family g e a a' i

def discriminant_element (a₀ : 𝒞.θ) (α : 𝒞.A) : base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  X (den true) * X (den false) * X inject_unit *
    (∏ c : Bool, lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' (Polynomial.derivative (monic_polynomial_degree_dprime c))) *
      lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' ((Polynomial.derivative (monic_polynomial_degree_d0 c)).comp
        (poly_from_X_values c))) *
      lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' (poly_from_X_values_c c))) *
    lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' (evaluation_pair true (Sum.inl a₀))) *
    lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' (aeval (evaluation_pair true) (𝒞.Δ α))) *
    lift_element_gaussian_theta_transformations gen_base_element

end System

section section_anonymous

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open height_bound_roth_theorem

def normalized_coefficient_map (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (t : height_bound_roth_theorem 𝒞 d₀ d') : WittVector p S :=
  if matches_bool_inl true t then x t * Ring.inverse (x (den true))
  else if matches_bool_inl false t then x t * Ring.inverse (x (den false))
  else if is_fin_dprime_subcase t then x t * Ring.inverse (x inject_unit) else x t

def eval_ring_hom_to_witt (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (normalized_coefficient_map x)

def mapped_evaluation (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) :
    tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((evaluation_pair c v).map (eval_ring_hom_to_witt x)).eval ρ

variable [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

def key_scalar_expression (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (monic_polynomial_degree_d0 c)).map (eval_ring_hom_to_witt x)).eval
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((poly_from_phi c f).map (eval_ring_hom_to_witt x)).eval ρ).coeff 0) ^ p *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (mapped_evaluation c x ρ) (P f)) ^ a *
    ((mapped_evaluation c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end section_anonymous

section main_theorem_structure_entropy_axioms_and_sumset_bounds

variable {𝒞 : Cone} {d₀ d' : ℕ}

open height_bound_roth_theorem

abbrev fixed_degree_two (𝒞 : Cone) (d₀ d' : ℕ) : height_bound_roth_theorem 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.weighted_homogeneity_condition (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.cone_good_point y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => t ^ 𝒞.action_2 l * y l) (P f) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y (P f)

def factorization_property_gaussian_theta_transformations (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')) :
    Prop :=
  R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 a' ∧ (∀ v ∈ R.vars, matches_bool_top c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, key_scalar_expression g a b a₀ c P x (ρ σ)

def existence_of_factorization_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P →
      ∀ c : Bool, ∃ R, factorization_property_gaussian_theta_transformations (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def congruence_between_factorizations : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
    ∀ R R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'),
      factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R → factorization_property_gaussian_theta_transformations p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
        (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 1)) * R) =
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 0)) * R')

def nonvanishing_under_factorization_gaussian_theta_transformations_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
    ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'), factorization_property_gaussian_theta_transformations p g a b a' a₀ true P R →
    ∀ (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ : Fin d' → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (monic_polynomial_degree_dprime true).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_evaluation true x (ρ σ)) (P f) ≠ 0) →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R ≠ 0

end main_theorem_structure_entropy_axioms_and_sumset_bounds

section Splitting

open height_bound_roth_theorem

def root_factorization_over_alg_closed : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
    IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        discriminant_of_polynomial ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)) d' h =
          ∏ σ, h.eval (ρ σ)

def root_factorization_implication : Prop := witt_vector_root_factorization → root_factorization_over_alg_closed

end Splitting

section section_name_13

open height_bound_roth_theorem NumberField Height Module

def logheight_one_bound : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def cone_admissibility_from_vanishing_gaussian_theta_transformations_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (evaluation_pair true) (𝒞.Δ α))))).coeff 0) →
    ((monic_polynomial_degree_dprime true).map (eval_ring_hom_to_witt x)).eval ρ = 0 → 𝒞.cone_good_point (mapped_evaluation true x ρ)

def main_height_inequality_gaussian_theta_transformations : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) → aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / d') →
      ∃ ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (inject_fin_six 2) ∧
        (∀ l, bounded_height_framework.negation_vector (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, matches_bool_top true l → bounded_height_framework.negation_vector (ζ l) ≤ bounded_height_framework.negation_vector (ζ (den true)) + C) ∧
        a' * bounded_height_framework.negation_vector (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (inject_fin_six 2) : ℤ) : ℝ)

def main_theorem_chain_gaussian_theta_transformations_2 : Prop :=
  diophantine_approximation_statement_gaussian_theta_transformations → effective_nullstellensatz_gaussian_theta_transformations_3 → root_factorization_over_alg_closed → existence_of_factorization_gaussian_theta_transformations → congruence_between_factorizations →
    nonvanishing_under_factorization_gaussian_theta_transformations_3 → cone_admissibility_from_vanishing_gaussian_theta_transformations_3 → main_height_inequality_gaussian_theta_transformations → cone_bound_transfer_gaussian_theta_transformations →
    cone_height_bound_gaussian_theta_transformations_2 → cone_has_uniform_linear_bound

end section_name_13

section h_section_name

open height_bound_roth_theorem

def witt_vector_uniqueness_proposition : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth), 𝒞.weighted_homogeneity_condition p g e b P →
    ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ = 0 →
      ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      key_scalar_expression g a b a₀ c P x ρ = key_scalar_expression g a b a₀ c P x ρ'

def witt_uniqueness_implies_proposition_gaussian_theta_transformations_2 : Prop := witt_vector_uniqueness_proposition → root_factorization_over_alg_closed → congruence_between_factorizations

def witt_uniqueness_implies_another_proposition : Prop := witt_vector_uniqueness_proposition → existence_of_factorization_gaussian_theta_transformations

end h_section_name

end bounded_height_framework.gaussian_theta_transformations
