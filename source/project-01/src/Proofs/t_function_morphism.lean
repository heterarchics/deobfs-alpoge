module

public import Proofs.matrix_exponent_subadditivity

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction

variable {P : Type} [Fintype P]

def is_t_function_of_n (a : flat_instance_indexed_norm_entropy_fiber) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, chi_extended (x = n p) * c p

theorem is_t_function_of_n.mapped_sub {a b : flat_instance_indexed_norm_entropy_fiber} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : is_t_function_of_n a n c)
    (hb : is_t_function_of_n b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.step_integral (n p) ≤ b.step_integral (n' p)) : a.structure_dominance_transitive_closure b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (flat_instance_indexed_norm_entropy_fiber.kernel_induced_morphism (conjunctive_kernel_mem a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).mapped_sub
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (chi_extended (∀ v, R v x _)), sum_indicator_eq_at_indexed_norm_entropy_fiber, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (prop_indicator_ne_zero_iff.1 hK)
    exact hw p

theorem is_t_function_of_n.flat_glue_vertex {a : flat_instance_indexed_norm_entropy_fiber} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : is_t_function_of_n a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → grid_pair) :
    is_t_function_of_n (a.flat_glue_vertex v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (prop_indicator_mul_c _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem product_t_function_indicator {a : ι → weighted_family A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = chi_extended (x = ψ i ω))
    (α : ι × A) (z) : (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).T α z = chi_extended (z = weighted_family.pair_shift a α.1 (ψ α.1 α.2)) := by
  simp only [weighted_family.pi_T_expand_sigma, h, mul_comm (chi_extended (z = _)), sum_indicator_eq_at_indexed_norm_entropy_fiber]

theorem matrix_sum_decomposition (s : ℝ) {b : κ → weighted_family A} {a : ι → weighted_family A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = chi_extended (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = chi_extended (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    is_t_function_of_n (onepoint_action s b a m)
      (fun p : κ × ι × A => Sum.rec (weighted_family.pair_shift b p.1 (φ p.1 p.2.2)) (weighted_family.pair_shift a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : chi_extended (z = Sum.rec (weighted_family.pair_shift b k (φ k ω)) (weighted_family.pair_shift a i (ψ i ω))) =
      (weighted_family.main_existence_theorem_homogeneous_approximation_4 b).T (k, ω) (fun l => z (.inl l)) * (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((prop_indicator_and_mul _ _).trans (congrArg₂ (· * ·) (product_t_function_indicator hb _ _) (product_t_function_indicator ha _ _)).symm)
    refine congrArg chi_extended (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [onepoint_action, flat_instance_indexed_norm_entropy_fiber.up, growth_estimate, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction
