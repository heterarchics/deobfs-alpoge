import Proofs.kaehler_derivation_smoothness

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure torsion_valuation_setup {s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : has_transcendence_basis k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.invert_coordinate b)
  subalgebra_inclusion : ∀ b, Y₀.invert_coordinate (b₀ b) ≤ Y.invert_coordinate b
  growth_bound_local_lipschitz : ∀ b (q : PrimeSpectrum (Y.invert_coordinate b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), kaehler_smoothness_witness_condition Y₀ Y g d (b₀ b) b q z a l

abbrev associated_submodule {s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.invert_coordinate b) (derivation_with_scalar_type k K) :=
  derivation_stabilizing_submodule Y b (span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b)

abbrev dual_submodule_at_branch {s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.invert_coordinate b) (Module.Dual K (derivation_with_scalar_type k K)) :=
  dual_annihilator_submodule Y b (associated_submodule Y₀ Y g d b₀ b)

structure IdealSheafDataStructure {s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → derivation_with_scalar_type k K
  ω : Fin P → Module.Dual K (derivation_with_scalar_type k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  e_at_least_one : 1 ≤ e
  h_one_le_e_b : 1 ≤ eB
  is_homogeneous : ∀ i l, (σ i l).IsHomogeneous e
  theta_homogeneous : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  homogeneous_2 : ∀ a, (u a).IsHomogeneous (kf + 1)
  b_is_homogeneous_2 : ∀ l, (B l).IsHomogeneous eB
  witt_vector_eval_eq : ∀ i l, aeval Y.x (σ i l) = apply_derivation_with_scalar (ν i) (Y.x l)
  aeval_theta_eq_omega : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  valuation_of_one_minus_product : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  aeval_eq_beta : ∀ l, aeval Y.x (B l) = β l
  assoc_submodule_eq : ∀ b, associated_submodule Y₀ Y g d b₀ b =
    Submodule.span (Y.invert_coordinate b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  kaehler_span_eq : ∀ b, dual_submodule_at_branch Y₀ Y g d b₀ b =
    Submodule.span (Y.invert_coordinate b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  span_eval_eq : ∀ b, span_of_eval_divided_by_power Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.invert_coordinate b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  step_bound_transfer : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
