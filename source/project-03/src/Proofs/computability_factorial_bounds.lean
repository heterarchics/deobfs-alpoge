import Proofs.step_threshold_bounds

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def bounding_function_k_b (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    threshold_bound_exponential_and_computability_lemmas d n (2 * n)
      (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d (2 * (2 * b) * power_2d_d_plus_1 d))) k
      (2 * (2 * b) + 2 * (2 * b) * power_2d_d_plus_1 d + 2)

def max_bound_N_and_bounding (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (bounding_function_k_b k (B k H) + 1)

variable {α : Type*} [Primcodable α]

private theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_two_nat_pow_exponential_and_computability_lemmas.to_comp.comp hf hg

private theorem computable_factorial_height_and_lattice_definitions_3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial_exponential_and_computability_lemmas.to_comp.comp hf

private theorem computable_finset_sup_of_computable {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_of_computable_exponential_and_computability_lemmas_2 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => poly_bound_d (d a) := by
  unfold poly_bound_d
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 4) (computable_nat_pow_of_computable hd (.const 2)))
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions (computable_nat_pow_of_computable (.const 2)
      (computable_add_height_and_lattice_definitions hd (.const 2))) (.const 1)) (computable_add_height_and_lattice_definitions hd (.const 1)))

private theorem computable_of_computable_exponential_and_computability_lemmas_3 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => degree_bound_n_d_h (n a) (d a) (h a) := by
  have hL := computable_of_computable_exponential_and_computability_lemmas_2 hd
  unfold degree_bound_n_d_h
  exact computable_add_height_and_lattice_definitions (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions hn hh) hL) (computable_mul_height_and_lattice_definitions (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_of_computable_exponential_and_computability_lemmas_4 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => factorial_power_bound_height_and_lattice_definitions_2 (n a) (b a) := by
  unfold factorial_power_bound_height_and_lattice_definitions_2
  exact computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hn) (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hb (.const 1)) hn)

private theorem computable_of_computable_exponential_and_computability_lemmas_5 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => linear_bound_s_D0 (s a) (D a) := by
  unfold linear_bound_s_D0
  exact computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hs) hD) (.const 1)

private theorem computable_of_computable_exponential_and_computability_lemmas_6 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => bound_s_D0 (s a) (D a) := by
  unfold bound_s_D0
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hs (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hs) hD) (computable_mul_height_and_lattice_definitions (.const 2) hD))
    (.const 1))) (.const 1)) (computable_add_height_and_lattice_definitions hs (.const 1))

private theorem computable_of_computable_exponential_and_computability_lemmas_7 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => bound_s_m_D0_h (s a) (m a) (D a) (h a) := by
  have hT := computable_of_computable_exponential_and_computability_lemmas_6 hs hD
  unfold bound_s_m_D0_h
  exact computable_mul_height_and_lattice_definitions hm (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hm (.const 1)) hT)
    (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hT (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_composition_ntk {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => bound_N_T_hA (N a) (T a) (h a) := by
  unfold bound_N_T_hA
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hN)
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hT (.const 2)) hN))
    (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hN hh) (.const 1))

private theorem computable_composition_single_arg {d : α → ℕ} (hd : Computable d) :
    Computable fun a => power_2d_d_plus_1 (d a) := by
  unfold power_2d_d_plus_1
  exact computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) hd) (computable_add_height_and_lattice_definitions hd (.const 1))

private theorem computable_composition_ehn {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => eval_bound_formula (E a) (h a) (n a) := by
  unfold eval_bound_formula
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hE (.const 1))
    (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hh (computable_mul_height_and_lattice_definitions hE hn)) (.const 1))

private theorem computable_composition_nh {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => coeff_bound_formula (n a) (H a) := by
  unfold coeff_bound_formula
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hn (.const 1))
    (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hH
      (computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hn (.const 1)) hn))
      (computable_mul_height_and_lattice_definitions (computable_nat_pow_of_computable (.const 3) (computable_add_height_and_lattice_definitions hn (.const 1)))
        (computable_add_height_and_lattice_definitions hn (.const 1)))) (.const 1))

private theorem computable_composition_sde {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => step_count_bound_exponential_and_computability_lemmas (s a) (D a) (E a) := by
  unfold step_count_bound_exponential_and_computability_lemmas
  exact computable_mul_height_and_lattice_definitions (computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) (computable_of_computable_exponential_and_computability_lemmas_5 hs hD)) hs)
    (computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_of_computable_exponential_and_computability_lemmas_6 hs hD) (.const 1)) hE)

private theorem computable_composition_six_args {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => threshold_bound_exponential_and_computability_lemmas (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computable_composition_sde hs hD hE
  have hH : Computable fun a => aux_bound_param_computation (s a) (m a) (D a) (E a) (h a) := by
    unfold aux_bound_param_computation
    exact computable_composition_nh hn (computable_composition_ntk
      (computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) (computable_of_computable_exponential_and_computability_lemmas_5 hs hD)) hs)
      (computable_of_computable_exponential_and_computability_lemmas_6 hs hD)
      (computable_of_computable_exponential_and_computability_lemmas_7 hs hm hD (computable_composition_ehn hE hh hn)))
  unfold threshold_bound_exponential_and_computability_lemmas
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hn (.const 1))
    (computable_nat_pow_of_computable (.const 3) (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hd) hH))

private theorem computable_nested_tuple_composition : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    threshold_bound_exponential_and_computability_lemmas q.2 q.1.2 (2 * q.1.2)
      (factorial_power_bound_height_and_lattice_definitions_2 q.1.2 (degree_bound_n_d_h q.1.2 q.2 (2 * (2 * q.1.1.2) * power_2d_d_plus_1 q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * power_2d_d_plus_1 q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    computable_mul_height_and_lattice_definitions (.const 2) (computable_mul_height_and_lattice_definitions (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => power_2d_d_plus_1 q.2 := computable_composition_single_arg hd
  have h_ball_bound_2 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * power_2d_d_plus_1 q.2 :=
    computable_mul_height_and_lattice_definitions hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := computable_mul_height_and_lattice_definitions (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      factorial_power_bound_height_and_lattice_definitions_2 q.1.2 (degree_bound_n_d_h q.1.2 q.2 (2 * (2 * q.1.1.2) * power_2d_d_plus_1 q.2)) :=
    computable_of_computable_exponential_and_computability_lemmas_4 hn (computable_of_computable_exponential_and_computability_lemmas_3 hn hd h_ball_bound_2)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * power_2d_d_plus_1 q.2 + 2 :=
    computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hb h_ball_bound_2) (.const 2)
  exact computable_composition_six_args hd hn h2n hD hk hh

private theorem computable_binary_function : Computable₂ bounding_function_k_b := by
  have opaque_X_property_from_group_data : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      threshold_bound_exponential_and_computability_lemmas d q.2 (2 * q.2)
        (factorial_power_bound_height_and_lattice_definitions_2 q.2 (degree_bound_n_d_h q.2 d (2 * (2 * q.1.2) * power_2d_d_plus_1 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * power_2d_d_plus_1 d + 2) :=
    computable_finset_sup_of_computable (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => threshold_bound_exponential_and_computability_lemmas d q.2 (2 * q.2)
        (factorial_power_bound_height_and_lattice_definitions_2 q.2 (degree_bound_n_d_h q.2 d (2 * (2 * q.1.2) * power_2d_d_plus_1 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * power_2d_d_plus_1 d + 2))
      (computable_add_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 (Computable.fst.comp .fst)) (.const 1))
      computable_nested_tuple_composition
  exact computable_finset_sup_of_computable (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      threshold_bound_exponential_and_computability_lemmas d n (2 * n)
        (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d (2 * (2 * p.2) * power_2d_d_plus_1 d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * power_2d_d_plus_1 d + 2))
    (computable_add_height_and_lattice_definitions .fst (.const 1)) opaque_X_property_from_group_data

theorem computable_composition_bn {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (max_bound_N_and_bounding B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computable_add_height_and_lattice_definitions (computable_binary_function.comp .fst hB) (.const 1))

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
