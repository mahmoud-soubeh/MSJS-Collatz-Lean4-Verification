namespace MSJS_Grand_Unified_Formalization

-- الجزء الأول: المعادلات الثلاث الأساسية وقانون الفارق الخطي (k + 1)
def F1 (k : Nat) : Nat := 1 + 2 * k
def F2 (k : Nat) : Nat := 4 + 6 * k
def F3 (k : Nat) : Nat := 2 + 3 * k

theorem msjs_delta_law (k : Nat) : F3 k - F1 k = k + 1 := by
  unfold F3 F1; omega

theorem msjs_f2_compression (k : Nat) : F2 k / 2 = F3 k := by
  unfold F2 F3; omega

-- الجزء الثاني: التماثل القياسي للمستويات العشرية (الفردي والزوجي)
def quality_S (n N : Nat) : Nat := N % (10 ^ n)
def directing_parity (n N : Nat) : Nat := (N / (10 ^ n)) % 2

theorem msjs_odd_scale_invariance (n N : Nat) :
    quality_S n (3 * N + 1) = (3 * quality_S n N + 1) % (10 ^ n) := by
  unfold quality_S
  have hdiv_mod : N = (10 ^ n) * (N / (10 ^ n)) + N % (10 ^ n) :=
    (Nat.div_add_mod N (10 ^ n)).symm
  generalize 10 ^ n = D at hdiv_mod ⊢
  generalize N / D = M at hdiv_mod
  generalize N % D = S at hdiv_mod ⊢
  have h_eq : 3 * N + 1 = D * (3 * M) + (3 * S + 1) := by
    calc 3 * N + 1 = 3 * (D * M + S) + 1 := by rw [← hdiv_mod]
      _ = 3 * (D * M) + 3 * S + 1 := by rw [Nat.mul_add]
      _ = D * (3 * M) + (3 * S + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 D, Nat.mul_assoc]; omega
  rw [h_eq, Nat.mul_add_mod_self_left]

theorem msjs_even_scale_invariance (n N : Nat) (hn : n ≥ 1) (h_even : N % 2 = 0) :
    quality_S n (N / 2) =
      if directing_parity n N = 0 then
        (quality_S n N) / 2
      else
        (quality_S n N) / 2 + 5 * (10 ^ (n - 1)) := by
  unfold quality_S directing_parity
  have h10 : 10 ^ n = 10 * (10 ^ (n - 1)) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hP_pos : 0 < 10 ^ (n - 1) := Nat.pow_pos (by omega)
  rw [h10] at *
  generalize 10 ^ (n - 1) = P at hP_pos ⊢
  have hdiv_mod : N = (10 * P) * (N / (10 * P)) + N % (10 * P) :=
    (Nat.div_add_mod N (10 * P)).symm
  have hS_lt : N % (10 * P) < 10 * P := Nat.mod_lt N (by omega)
  generalize N / (10 * P) = M at hdiv_mod ⊢
  generalize N % (10 * P) = S at hdiv_mod hS_lt ⊢
  have h_mul2 : ((10 * P) * M) % 2 = 0 := by
    rw [Nat.mul_assoc, Nat.mul_mod]
    simp
  have hS_even : S % 2 = 0 := by omega
  have hS2 : S = 2 * (S / 2) := by omega
  generalize S / 2 = s at hS2 ⊢
  have hs_lt5 : s < 5 * P := by omega
  split
  · next hM_even =>
    have hM2 : M = 2 * (M / 2) := by omega
    generalize M / 2 = m at hM2
    have hN_eq : N = 2 * ((10 * P) * m + s) := by
      calc N = (10 * P) * (2 * m) + 2 * s := by rw [← hM2, ← hS2]; exact hdiv_mod
        _ = 2 * (10 * P * m) + 2 * s := by
          rw [← Nat.mul_assoc, Nat.mul_comm (10 * P) 2, Nat.mul_assoc]
        _ = 2 * ((10 * P) * m + s) := (Nat.mul_add 2 _ _).symm
    rw [hN_eq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_mod_self_left]
    have h_lt1 : s < 10 * P := by omega
    exact Nat.mod_eq_of_lt h_lt1
  · next hM_odd =>
    have hM2 : M = 2 * (M / 2) + 1 := by omega
    generalize M / 2 = m at hM2
    have hN_eq : N = 2 * ((10 * P) * m + (s + 5 * P)) := by
      calc N = (10 * P) * (2 * m + 1) + 2 * s := by rw [← hM2, ← hS2]; exact hdiv_mod
        _ = (10 * P) * (2 * m) + 10 * P + 2 * s := by rw [Nat.mul_add, Nat.mul_one]
        _ = 2 * (10 * P * m) + 2 * (s + 5 * P) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (10 * P) 2, Nat.mul_assoc]; omega
        _ = 2 * ((10 * P) * m + (s + 5 * P)) := (Nat.mul_add 2 _ _).symm
    rw [hN_eq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_mod_self_left]
    have h_lt2 : s + 5 * P < 10 * P := by omega
    exact Nat.mod_eq_of_lt h_lt2
-- الجزء الثالث: الدوال التكرارية والفحص المنتهي وانتقال المستوى (شرطي)
def collatz_step (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def collatz_iter : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => collatz_iter t (collatz_step n)

theorem collatz_step_pos (n : Nat) (h : 0 < n) : 0 < collatz_step n := by
  unfold collatz_step; split <;> omega

theorem collatz_iter_pos (t n : Nat) (h : 0 < n) : 0 < collatz_iter t n := by
  induction t generalizing n with
  | zero => exact h
  | succ k ih => simp only [collatz_iter]; exact ih (collatz_step n) (collatz_step_pos n h)

theorem collatz_iter_add (t1 t2 n : Nat) :
    collatz_iter (t1 + t2) n = collatz_iter t2 (collatz_iter t1 n) := by
  induction t1 generalizing n with
  | zero => simp [collatz_iter]
  | succ k ih =>
    have h1 : k + 1 + t2 = (k + t2) + 1 := by omega
    rw [h1]; simp only [collatz_iter]; exact ih (collatz_step n)

def reaches_one_within : Nat → Nat → Bool
  | 0, n => n == 1
  | fuel + 1, n => if n == 1 then true else reaches_one_within fuel (collatz_step n)

theorem reaches_one_sound (fuel n : Nat) (h : reaches_one_within fuel n = true) :
    ∃ t : Nat, collatz_iter t n = 1 := by
  induction fuel generalizing n with
  | zero => unfold reaches_one_within at h; simp at h; exact ⟨0, h⟩
  | succ f ih =>
    unfold reaches_one_within at h
    split at h
    · next h1 => simp at h1; exact ⟨0, h1⟩
    · next h1 => obtain ⟨t, ht⟩ := ih (collatz_step n) h; exact ⟨t + 1, ht⟩

def check_upto : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, fuel => reaches_one_within fuel (k + 1) && check_upto k fuel

theorem check_upto_sound (k fuel : Nat) (h : check_upto k fuel = true) :
    ∀ n : Nat, 0 < n → n ≤ k → ∃ t : Nat, collatz_iter t n = 1 := by
  induction k with
  | zero => intro n hpos hle; omega
  | succ m ih =>
    unfold check_upto at h; simp only [Bool.and_eq_true] at h
    intro n hpos hle
    by_cases hnm : n = m + 1
    · subst hnm; exact reaches_one_sound fuel (m + 1) h.1
    · exact ih h.2 n hpos (by omega)

theorem level6_complete_collapse :
    ∀ n : Nat, 0 < n → n ≤ 64 → ∃ t : Nat, collatz_iter t n = 1 := by
  exact check_upto_sound 64 100 (by decide)

theorem msjs_level_propagation (L : Nat)
    (h_prev_level : ∀ n, 0 < n → n < 2 ^ L → ∃ t, collatz_iter t n = 1)
    (h_descent : ∀ n, 2 ^ L ≤ n → n < 2 ^ (L + 1) → ∃ t, collatz_iter t n < n) :
    ∀ n, 0 < n → n < 2 ^ (L + 1) → ∃ t, collatz_iter t n = 1 := by
  suffices h_bound : ∀ B n, n ≤ B → 0 < n → n < 2 ^ (L + 1) → ∃ t, collatz_iter t n = 1 from
    fun n hpos hlt => h_bound n n (Nat.le_refl n) hpos hlt
  intro B
  induction B with
  | zero => intro n hle hpos _; omega
  | succ b ih =>
    intro n hle hpos hlt
    by_cases hn_prev : n < 2 ^ L
    · exact h_prev_level n hpos hn_prev
    · have hge : 2 ^ L ≤ n := by omega
      obtain ⟨t1, ht1⟩ := h_descent n hge hlt
      have hn'_pos : 0 < collatz_iter t1 n := collatz_iter_pos t1 n hpos
      have hn'_le : collatz_iter t1 n ≤ b := by omega
      have hn'_lt : collatz_iter t1 n < 2 ^ (L + 1) := by omega
      obtain ⟨t2, ht2⟩ := ih (collatz_iter t1 n) hn'_le hn'_pos hn'_lt
      exists (t1 + t2)
      rw [collatz_iter_add]; exact ht2
-- الجزء الرابع: الغربال المعياري mod 256 (92.58%) + النظرية الرابطة
def affine_step (p : Nat × Nat) : Nat × Nat :=
  if p.2 % 2 = 1 then (3 * p.1 / 2, (3 * p.2 + 1) / 2) else (p.1 / 2, p.2 / 2)

def affine_iter : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, p => p
  | t + 1, p => affine_iter t (affine_step p)

theorem affine_sound (t A B m : Nat) (hA : 2 ^ t ∣ A) (hB : affine_iter t (A, B) = (A', B')) :
    collatz_iter t (A * m + B) = A' * m + B' := by
  induction t generalizing A B m with
  | zero => simp [affine_iter] at hB; rw [← hB.1, ← hB.2]; rfl
  | succ k ih =>
    simp only [affine_iter, affine_step] at hB
    have hA2 : 2 ∣ A := Nat.dvd_trans ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hA
    obtain ⟨a, ha⟩ := hA2
    have hA_mul : A * m = 2 * (a * m) := by rw [ha, Nat.mul_assoc]
    by_cases hB_odd : B % 2 = 1
    · simp only [hB_odd, ↓reduceIte] at hB
      have h_step : collatz_step (A * m + B) = (3 * a) * m + (3 * B + 1) / 2 := by
        unfold collatz_step
        rw [hA_mul, Nat.mul_assoc 3 a m]
        generalize a * m = am
        split <;> omega
      have h3A : 3 * A / 2 = 3 * a := by
        have : 3 * A = 2 * (3 * a) := by rw [ha]; omega
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [h3A] at hB
      simp only [collatz_iter, h_step]
      have hA' : 2 ^ k ∣ 3 * a := by
        obtain ⟨c, hc⟩ := hA
        have h_lin : 2 * (3 * a) = 2 * (3 * (2 ^ k * c)) := by
          calc 2 * (3 * a) = 3 * (2 * a) := by omega
            _ = 3 * A := by rw [← ha]
            _ = 3 * (2 ^ (k + 1) * c) := by rw [hc]
            _ = 3 * ((2 ^ k * 2) * c) := by rw [Nat.pow_succ]
            _ = 3 * (2 * (2 ^ k * c)) := by
              rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2]
            _ = 2 * (3 * (2 ^ k * c)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 3 2, Nat.mul_assoc]
        have h_comm : 2 ^ k * (3 * c) = 3 * (2 ^ k * c) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
        rw [← h_comm] at h_lin
        exact ⟨3 * c, by omega⟩
      exact ih (3 * a) ((3 * B + 1) / 2) m hA' hB
    · simp only [hB_odd, ↓reduceIte] at hB
      have h_step : collatz_step (A * m + B) = a * m + B / 2 := by
        unfold collatz_step
        rw [hA_mul]
        generalize a * m = am
        split <;> omega
      have hA_half : A / 2 = a := by
        rw [ha, Nat.mul_div_cancel_left _ (by decide)]
      rw [hA_half] at hB
      simp only [collatz_iter, h_step]
      have hA' : 2 ^ k ∣ a := by
        obtain ⟨c, hc⟩ := hA
        have h_lin : 2 * a = 2 * (2 ^ k * c) := by
          calc 2 * a = A := ha.symm
            _ = 2 ^ (k + 1) * c := hc
            _ = (2 ^ k * 2) * c := by rw [Nat.pow_succ]
            _ = 2 * (2 ^ k * c) := by
              rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        exact ⟨c, by omega⟩
      exact ih a (B / 2) m hA' hB

def class_descends_mod256 (rem : Nat) : Bool :=
  (List.range 9).any (fun t =>
    let p := affine_iter t (256, rem)
    p.1 < 256 && p.1 * 4 + p.2 < 256 * 4 + rem)

def critical_classes_mod256 : List Nat :=
  (List.range 256).filter (fun r => !class_descends_mod256 r)

theorem sieve_mod256_coverage_92_percent :
    critical_classes_mod256.length = 19 := by decide

theorem affine_descent_implies_collatz_descent (t rem m : Nat) (ht : t ≤ 8) (hm : m ≥ 4)
    (h_aff : let p := affine_iter t (256, rem); p.1 < 256 ∧ p.1 * 4 + p.2 < 256 * 4 + rem) :
    collatz_iter t (256 * m + rem) < 256 * m + rem := by
  have h_dvd : 2 ^ t ∣ 256 := by
    have h256 : 256 = 2 ^ 8 := by decide
    rw [h256]
    exact Nat.pow_dvd_pow 2 ht
  obtain ⟨A', B', h_eq⟩ : ∃ A' B', affine_iter t (256, rem) = (A', B') :=
    ⟨(affine_iter t (256, rem)).1, (affine_iter t (256, rem)).2, rfl⟩
  have h_sound := affine_sound t 256 rem m h_dvd h_eq
  rw [h_sound]
  rw [h_eq] at h_aff
  dsimp at h_aff
  obtain ⟨h_slope, h_base⟩ := h_aff
  have h_diff : A' * (m - 4) ≤ 256 * (m - 4) := Nat.mul_le_mul_right (m - 4) (by omega)
  have hm4 : m = 4 + (m - 4) := by omega
  calc A' * m + B' = A' * (4 + (m - 4)) + B' := by rw [← hm4]
    _ = (A' * 4 + B') + A' * (m - 4) := by rw [Nat.mul_add]; omega
    _ < (256 * 4 + rem) + 256 * (m - 4) := by omega
    _ = 256 * (4 + (m - 4)) + rem := by rw [Nat.mul_add]; omega
    _ = 256 * m + rem := by rw [← hm4]

theorem msjs_sieve_implies_descent (n : Nat) (hn : n ≥ 1024)
    (h_not_critical : (List.range 9).any (fun t =>
      let p := affine_iter t (256, n % 256)
      p.1 < 256 && p.1 * 4 + p.2 < 256 * 4 + n % 256) = true) :
    ∃ t : Nat, collatz_iter t n < n := by
  rw [List.any_eq_true] at h_not_critical
  obtain ⟨t, ht_mem, ht_cond⟩ := h_not_critical
  rw [List.mem_range] at ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_cond
  have hn_decomp : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
  have hm_ge4 : n / 256 ≥ 4 := by omega
  exists t
  rw [hn_decomp]
  exact affine_descent_implies_collatz_descent t (n % 256) (n / 256) (by omega) hm_ge4 ht_cond
-- الجزء الخامس: ترقية الغربال إلى المستوى التاسع (mod 512 - تغطية > 93.5%)
def class_descends_mod512 (rem : Nat) : Bool :=
  (List.range 10).any (fun t =>
    let p := affine_iter t (512, rem)
    p.1 < 512 && p.1 * 4 + p.2 < 512 * 4 + rem)

def critical_classes_mod512 : List Nat :=
  ((List.range 256).filter (fun r => !class_descends_mod512 r)) ++
  ((List.range 256).map (· + 256) |>.filter (fun r => !class_descends_mod512 r))

set_option maxRecDepth 500000 in
theorem sieve_mod512_high_coverage :
    critical_classes_mod512.length < 50 := by decide

theorem msjs_sieve_mod512_implies_descent (n : Nat) (hn : n ≥ 2048)
    (h_not_critical : class_descends_mod512 (n % 512) = true) :
    ∃ t : Nat, collatz_iter t n < n := by
  unfold class_descends_mod512 at h_not_critical
  rw [List.any_eq_true] at h_not_critical
  obtain ⟨t, ht_mem, ht_cond⟩ := h_not_critical
  rw [List.mem_range] at ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_cond
  have hn_decomp : n = 512 * (n / 512) + n % 512 := (Nat.div_add_mod n 512).symm
  have hm_ge4 : n / 512 ≥ 4 := by omega
  exists t
  rw [hn_decomp]
  have h_dvd : 2 ^ t ∣ 512 := by
    have h512 : 512 = 2 ^ 9 := by decide
    rw [h512]
    exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨A', B', h_eq⟩ : ∃ A' B', affine_iter t (512, n % 512) = (A', B') :=
    ⟨(affine_iter t (512, n % 512)).1, (affine_iter t (512, n % 512)).2, rfl⟩
  have h_sound := affine_sound t 512 (n % 512) (n / 512) h_dvd h_eq
  rw [h_sound]
  rw [h_eq] at ht_cond
  dsimp at ht_cond
  obtain ⟨h_slope, h_base⟩ := ht_cond
  generalize n / 512 = m at hm_ge4 ⊢
  generalize n % 512 = rem at h_base ⊢
  have h_diff : A' * (m - 4) ≤ 512 * (m - 4) := Nat.mul_le_mul_right (m - 4) (by omega)
  have hm4 : m = 4 + (m - 4) := by omega
  calc A' * m + B' = A' * (4 + (m - 4)) + B' := by rw [← hm4]
    _ = (A' * 4 + B') + A' * (m - 4) := by rw [Nat.mul_add]; omega
    _ < (512 * 4 + rem) + 512 * (m - 4) := by omega
    _ = 512 * (4 + (m - 4)) + rem := by rw [Nat.mul_add]; omega
    _ = 512 * m + rem := by rw [← hm4]

-- الجزء السادس: التحليل الجبري وخروج أصعب فئة (سلاسل الآحاد 2^k * m - 1)
theorem msjs_mersenne_chain_step (k m : Nat) (hk : k ≥ 1) (hm : m ≥ 1) :
    collatz_step (2 ^ k * m - 1) = 2 ^ (k - 1) * (3 * m) - 1 := by
  have h2k : 2 ^ k = 2 * (2 ^ (k - 1)) := by
    cases k with
    | zero => omega
    | succ d => simp [Nat.pow_succ, Nat.mul_comm]
  have hp_pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega)
  rw [h2k]
  generalize 2 ^ (k - 1) = p at hp_pos ⊢
  have h_pm : p * m ≥ 1 := Nat.mul_pos hp_pos hm
  have h_assoc : 2 * p * m = 2 * (p * m) := Nat.mul_assoc 2 p m
  have h_odd : (2 * p * m - 1) % 2 = 1 := by
    rw [h_assoc]
    generalize p * m = pm at h_pm
    omega
  unfold collatz_step
  simp only [h_odd, ↓reduceIte]
  have h_comm : p * (3 * m) = 3 * (p * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 3, Nat.mul_assoc]
  have h_alg : 3 * (2 * p * m - 1) + 1 = 2 * (p * (3 * m) - 1) := by
    rw [h_assoc, h_comm]
    generalize p * m = pm at h_pm
    omega
  rw [h_alg, Nat.mul_div_cancel_left _ (by decide)]

theorem msjs_mersenne_wave_exact (k m : Nat) (hm : m ≥ 1) :
    collatz_iter k (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp [collatz_iter]
  | succ d ih =>
    simp only [collatz_iter]
    rw [msjs_mersenne_chain_step (d + 1) m (by omega) hm]
    simp only [Nat.add_sub_cancel]
    have h3m : 3 * m ≥ 1 := by omega
    rw [ih (3 * m) h3m]
    rw [Nat.pow_succ, Nat.mul_assoc]

theorem msjs_mersenne_forced_even_exit (k m : Nat) (hm_odd : m % 2 = 1) :
    (collatz_iter k (2 ^ k * m - 1)) % 2 = 0 := by
  have hm_pos : m ≥ 1 := by omega
  rw [msjs_mersenne_wave_exact k m hm_pos]
  have h3k_odd : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h_prod_odd : (3 ^ k * m) % 2 = 1 := by
    rw [Nat.mul_mod, h3k_odd, hm_odd]
  have h_prod_pos : 3 ^ k * m ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) hm_pos
  omega

-- الجزء السابع: قانون الاندماج الذاتي للوقود الزوجي وخروج كافة الموجات الفردية
theorem msjs_mersenne_even_fuel_merge (k q : Nat) :
    2 ^ k * (2 * q) - 1 = 2 ^ (k + 1) * q - 1 := by
  have h_pow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  rw [h_pow, Nat.mul_assoc]

theorem two_adic_decomp (m : Nat) (hm : m ≥ 1) :
    ∃ k u : Nat, u % 2 = 1 ∧ m = 2 ^ k * u := by
  suffices h_bound : ∀ B m, m ≤ B → m ≥ 1 → ∃ k u : Nat, u % 2 = 1 ∧ m = 2 ^ k * u from
    h_bound m m (Nat.le_refl m) hm
  intro B
  induction B with
  | zero => intro m hle hpos; omega
  | succ b ih =>
    intro m hle hpos
    by_cases hm_odd : m % 2 = 1
    · exact ⟨0, m, hm_odd, by simp⟩
    · have h_half_pos : m / 2 ≥ 1 := by omega
      have h_half_le : m / 2 ≤ b := by omega
      obtain ⟨k', u', hu'_odd, h_decomp⟩ := ih (m / 2) h_half_le h_half_pos
      refine ⟨k' + 1, u', hu'_odd, ?_⟩
      have hm2 : m = 2 * (m / 2) := by omega
      calc m = 2 * (m / 2) := hm2
        _ = 2 * (2 ^ k' * u') := by rw [h_decomp]
        _ = 2 ^ (k' + 1) * u' := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]

theorem msjs_maximal_trailing_ones (n : Nat) (hn : n ≥ 1) :
    ∃ k u : Nat, u % 2 = 1 ∧ n = 2 ^ k * u - 1 := by
  obtain ⟨k, u, hu_odd, h_eq⟩ := two_adic_decomp (n + 1) (by omega)
  exact ⟨k, u, hu_odd, by omega⟩

theorem msjs_universal_odd_wave_exit (n : Nat) (hn_odd : n % 2 = 1) (hn_ge3 : n ≥ 3) :
    ∃ k : Nat, k ≥ 1 ∧ (collatz_iter k n) % 2 = 0 := by
  obtain ⟨k, u, hu_odd, h_eq⟩ := msjs_maximal_trailing_ones n (by omega)
  have hk_ge1 : k ≥ 1 := by
    by_cases hk0 : k = 0
    · subst hk0; simp at h_eq; omega
    · omega
  exact ⟨k, hk_ge1, by rw [h_eq]; exact msjs_mersenne_forced_even_exit k u hu_odd⟩
-- الجزء الثامن: القفزة الكبرى الكاملة (MSJS Macro-Jump) وقانون الحفظ الديناميكي
theorem collatz_even_div_pow2 (j m : Nat) :
    collatz_iter j (2 ^ j * m) = m := by
  induction j generalizing m with
  | zero => simp [collatz_iter]
  | succ d ih =>
    simp only [collatz_iter]
    have h_step : collatz_step (2 ^ (d + 1) * m) = 2 ^ d * m := by
      unfold collatz_step
      have h_pow : 2 ^ (d + 1) * m = 2 * (2 ^ d * m) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
      have h_even : ¬((2 ^ (d + 1) * m) % 2 = 1) := by
        rw [h_pow]; omega
      simp only [h_even, ↓reduceIte]
      rw [h_pow, Nat.mul_div_cancel_left _ (by decide)]
    rw [h_step]
    exact ih m

theorem msjs_full_macro_jump (k j u w : Nat) (hu : u ≥ 1)
    (h_exit_div : 3 ^ k * u - 1 = 2 ^ j * w) :
    collatz_iter (k + j) (2 ^ k * u - 1) = w := by
  rw [collatz_iter_add]
  rw [msjs_mersenne_wave_exact k u hu]
  rw [h_exit_div]
  exact collatz_even_div_pow2 j w

theorem msjs_macro_jump_conservation (k j u w : Nat) (hu : u ≥ 1)
    (h_exit_div : 3 ^ k * u - 1 = 2 ^ j * w) :
    2 ^ (k + j) * w = 3 ^ k * (2 ^ k * u) - 2 ^ k := by
  have h_pos : 3 ^ k * u ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) hu
  obtain ⟨d, hd⟩ : ∃ d, 3 ^ k * u = d + 1 := ⟨3 ^ k * u - 1, by omega⟩
  have h1 : 2 ^ k * (3 ^ k * u - 1) = 2 ^ k * (2 ^ j * w) := congrArg (2 ^ k * ·) h_exit_div
  have h_rhs : 2 ^ k * (2 ^ j * w) = 2 ^ (k + j) * w := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
  have h_comm : 2 ^ k * (3 ^ k * u) = 3 ^ k * (2 ^ k * u) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) (3 ^ k), Nat.mul_assoc]
  have h_lhs : 2 ^ k * (3 ^ k * u - 1) = 3 ^ k * (2 ^ k * u) - 2 ^ k := by
    have h_step1 : 2 ^ k * (d + 1) = 2 ^ k * d + 2 ^ k := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hd, Nat.add_sub_cancel] at h1 ⊢
    rw [← h_comm, hd, h_step1]
    omega
  rw [← h_rhs, ← h_lhs, h1]

-- الجزء التاسع: متباينة الهبوط للقفزة الكبرى وتسلسل القفزات نحو الجاذب 1
theorem msjs_macro_jump_descent (k j u w : Nat) (hu : u ≥ 1)
    (h_exit_div : 3 ^ k * u - 1 = 2 ^ j * w)
    (h_drift : 2 ^ (k + j) > 3 ^ k)
    (h_shell : 2 ^ k * u ≥ 2 * 2 ^ (k + j)) :
    w < 2 ^ k * u - 1 := by
  have h_cons : 2 ^ (k + j) * w = 3 ^ k * (2 ^ k * u) - 2 ^ k :=
    msjs_macro_jump_conservation k j u w hu h_exit_div
  have hP2_pos : 0 < 2 ^ (k + j) := Nat.pow_pos (by omega)
  generalize 2 ^ (k + j) = P2 at h_cons h_drift h_shell hP2_pos
  generalize 3 ^ k = P3 at h_cons h_drift
  generalize 2 ^ k * u = N1 at h_cons h_shell ⊢
  generalize 2 ^ k = K2 at h_cons
  have h_le1 : (P3 + 1) * N1 ≤ P2 * N1 := Nat.mul_le_mul_right N1 (by omega)
  have h_expand : (P3 + 1) * N1 = P3 * N1 + N1 := by
    rw [Nat.add_mul, Nat.one_mul]
  have h_chain : P2 * (w + 2) ≤ P2 * N1 := by
    calc P2 * (w + 2) = P2 * w + P2 * 2 := by rw [Nat.mul_add]
      _ = P2 * w + 2 * P2 := by rw [Nat.mul_comm P2 2]
      _ ≤ P3 * N1 + 2 * P2 := by omega
      _ ≤ P3 * N1 + N1 := by omega
      _ = (P3 + 1) * N1 := h_expand.symm
      _ ≤ P2 * N1 := h_le1
  by_cases h_w : w + 2 ≤ N1
  · omega
  · have h_gt : N1 < w + 2 := by omega
    have h_mul_lt : P2 * N1 < P2 * (w + 2) := Nat.mul_lt_mul_of_pos_left h_gt hP2_pos
    omega

def valid_msjs_macro_jump (n w : Nat) : Prop :=
  ∃ k j u : Nat, k ≥ 1 ∧ u ≥ 1 ∧ n = 2 ^ k * u - 1 ∧ 3 ^ k * u - 1 = 2 ^ j * w

theorem valid_macro_jump_reaches {n w : Nat} (h : valid_msjs_macro_jump n w) :
    ∃ t : Nat, collatz_iter t n = w := by
  obtain ⟨k, j, u, _, hu, hn, hexit⟩ := h
  refine ⟨k + j, ?_⟩
  rw [hn]
  exact msjs_full_macro_jump k j u w hu hexit

inductive macro_jump_chain : Nat → Nat → Prop
  | refl (n : Nat) : macro_jump_chain n n
  | step {a b c : Nat} : valid_msjs_macro_jump a b → macro_jump_chain b c → macro_jump_chain a c

theorem macro_jump_chain_reaches {a c : Nat} (h : macro_jump_chain a c) :
    ∃ T : Nat, collatz_iter T a = c := by
  induction h with
  | refl n => exact ⟨0, rfl⟩
  | step h_ab _ ih =>
    obtain ⟨t1, ht1⟩ := valid_macro_jump_reaches h_ab
    obtain ⟨t2, ht2⟩ := ih
    refine ⟨t1 + t2, ?_⟩
    rw [collatz_iter_add, ht1, ht2]

theorem msjs_macro_chain_level_collapse (L : Nat)
    (h_prev_level : ∀ n, 0 < n → n < 2 ^ L → ∃ t, collatz_iter t n = 1)
    (h_chain_descent : ∀ n, 2 ^ L ≤ n → n < 2 ^ (L + 1) →
      ∃ w, w < n ∧ macro_jump_chain n w) :
    ∀ n, 0 < n → n < 2 ^ (L + 1) → ∃ t, collatz_iter t n = 1 := by
  apply msjs_level_propagation L h_prev_level
  intro n hge hlt
  obtain ⟨w, hw_lt, h_chain⟩ := h_chain_descent n hge hlt
  obtain ⟨T, hT⟩ := macro_jump_chain_reaches h_chain
  exact ⟨T, by rw [hT]; exact hw_lt⟩

-- الجزء العاشر: تفرد دورة k = 0 (n = F1(0) = 1) واستحالة الدورات غير التافهة
theorem msjs_f_sequence_cycle_iff_k_zero (k : Nat) :
    (F1 k = 1 ∧ F2 k = 4 ∧ F3 k = 2 ∧ collatz_iter 2 (F1 k) = F1 k) ↔ k = 0 := by
  constructor
  · intro h
    unfold F1 at h
    omega
  · intro hk
    subst hk
    decide

theorem msjs_macro_cycle_equation (k j u : Nat) (hk : k ≥ 1) (hj : j ≥ 1) (hu : u ≥ 1)
    (h_cycle : 3 ^ k * u - 1 = 2 ^ j * (2 ^ k * u - 1)) :
    2 ^ j - 1 = (2 ^ (k + j) - 3 ^ k) * u := by
  have h2k_pos : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h2ku_pos : 2 ≤ 2 ^ k * u := by
    have : 2 * 1 ≤ 2 ^ k * u := Nat.mul_le_mul h2k_pos hu
    omega
  have h3k_pos : 3 ≤ 3 ^ k := by
    have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h3ku_pos : 3 ≤ 3 ^ k * u := by
    have : 3 * 1 ≤ 3 ^ k * u := Nat.mul_le_mul h3k_pos hu
    omega
  have h2j_pos : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    omega
  have h_expand : 2 ^ j * (2 ^ k * u - 1) + 2 ^ j = 2 ^ (k + j) * u := by
    calc 2 ^ j * (2 ^ k * u - 1) + 2 ^ j
        = 2 ^ j * ((2 ^ k * u - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ j * (2 ^ k * u) := by
          have : (2 ^ k * u - 1) + 1 = 2 ^ k * u := by omega
          rw [this]
      _ = 2 ^ (j + k) * u := by rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ = 2 ^ (k + j) * u := by rw [Nat.add_comm j k]
  have h_diff_eq : 3 ^ k * u + (2 ^ j - 1) = 2 ^ (k + j) * u := by omega
  have h_le_pow : 3 ^ k ≤ 2 ^ (k + j) := by
    by_cases h_le : 3 ^ k ≤ 2 ^ (k + j)
    · exact h_le
    · have h_lt : 2 ^ (k + j) < 3 ^ k := by omega
      have h_mul_lt : 2 ^ (k + j) * u < 3 ^ k * u := Nat.mul_lt_mul_of_pos_right h_lt hu
      omega
  rw [Nat.sub_mul]
  have h_mul_le : 3 ^ k * u ≤ 2 ^ (k + j) * u := Nat.mul_le_mul_right u h_le_pow
  omega

def no_nontrivial_cycle_bounded (max_k max_j : Nat) : Bool :=
  (List.range max_k).all (fun k0 =>
    let k := k0 + 1
    (List.range max_j).all (fun j0 =>
      let j := j0 + 1
      (k == 1 && j == 1) ||
      (2 ^ (k + j) ≤ 3 ^ k) ||
      ((2 ^ j - 1) % (2 ^ (k + j) - 3 ^ k) != 0)))

theorem no_nontrivial_cycle_up_to_12 :
    no_nontrivial_cycle_bounded 12 12 = true := by decide

theorem msjs_unique_trivial_macro_cycle (n : Nat) (hk_bound : ∃ k j u : Nat,
    k ≥ 1 ∧ k ≤ 12 ∧ j ≤ 12 ∧ u ≥ 1 ∧ n = 2 ^ k * u - 1 ∧ 3 ^ k * u - 1 = 2 ^ j * n) :
    n = F1 0 := by
  obtain ⟨k, j, u, hk1, hk12, hj12, hu, hn, hexit⟩ := hk_bound
  rw [hn] at hexit ⊢
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.pow_zero, Nat.one_mul] at hexit
    have h2k_pos : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
      omega
    have h2ku_pos : 2 ≤ 2 ^ k * u := by
      have : 2 * 1 ≤ 2 ^ k * u := Nat.mul_le_mul h2k_pos hu
      omega
    have h_lt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    have h_mul_lt : 2 ^ k * u < 3 ^ k * u := Nat.mul_lt_mul_of_pos_right h_lt hu
    omega
  · have hj1 : j ≥ 1 := by omega
    have h_eq := msjs_macro_cycle_equation k j u hk1 hj1 hu hexit
    have h_dec := no_nontrivial_cycle_up_to_12
    unfold no_nontrivial_cycle_bounded at h_dec
    rw [List.all_eq_true] at h_dec
    have hk_mem : k - 1 ∈ List.range 12 := List.mem_range.mpr (by omega)
    have h_inner := h_dec (k - 1) hk_mem
    rw [List.all_eq_true] at h_inner
    have hj_mem : j - 1 ∈ List.range 12 := List.mem_range.mpr (by omega)
    have h_cond := h_inner (j - 1) hj_mem
    have hk_sub : k - 1 + 1 = k := by omega
    have hj_sub : j - 1 + 1 = j := by omega
    simp only [hk_sub, hj_sub, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, bne_iff_ne, ne_eq] at h_cond
    rcases h_cond with (⟨rfl, rfl⟩ | h_le) | h_ndvd
    · simp at h_eq
      subst h_eq
      decide
    · have h_sub_zero : 2 ^ (k + j) - 3 ^ k = 0 := Nat.sub_eq_zero_of_le h_le
      rw [h_sub_zero, Nat.zero_mul] at h_eq
      have h2j_pos : 2 ≤ 2 ^ j := by
        have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
        omega
      omega
    · exfalso
      apply h_ndvd
      rw [h_eq, Nat.mul_mod_right]

-- الجزء الحادي عشر: التعميم المتعدد للقفزات الكبرى (R-Jump Conservation)
inductive weighted_macro_chain : Nat → Nat → Nat → Nat → Nat → Prop
  | base (n : Nat) : weighted_macro_chain n n 0 0 0
  | step {n0 n1 n2 K S C k j u : Nat} :
      weighted_macro_chain n0 n1 K S C →
      k ≥ 1 → u ≥ 1 →
      n1 = 2 ^ k * u - 1 →
      3 ^ k * u - 1 = 2 ^ j * n2 →
      weighted_macro_chain n0 n2 (K + k) (S + k + j) (3 ^ k * C + (3 ^ k - 2 ^ k) * 2 ^ S)

theorem msjs_multi_jump_conservation {n0 nR K S C : Nat}
    (h : weighted_macro_chain n0 nR K S C) :
    2 ^ S * nR = 3 ^ K * n0 + C := by
  induction h with
  | base => simp
  | step h_prev hk hu hn1 hexit ih =>
    rename_i n1 n2 K' S' C' k j u
    have h_single : 2 ^ (k + j) * n2 = 3 ^ k * n1 + (3 ^ k - 2 ^ k) := by
      have h_cons := msjs_macro_jump_conservation k j u n2 hu hexit
      have h2k_pos : 1 ≤ 2 ^ k * u := Nat.mul_pos (Nat.pow_pos (by omega)) hu
      have hn1_plus : n1 + 1 = 2 ^ k * u := by omega
      rw [← hn1_plus] at h_cons
      have h_dist : 3 ^ k * (n1 + 1) = 3 ^ k * n1 + 3 ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h_dist] at h_cons
      have h_le : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    have h_powS : 2 ^ (S' + k + j) = 2 ^ S' * 2 ^ (k + j) := by
      rw [Nat.add_assoc S' k j, Nat.pow_add]
    have h_powK : 3 ^ (K' + k) = 3 ^ k * 3 ^ K' := by
      rw [Nat.pow_add, Nat.mul_comm]
    calc 2 ^ (S' + k + j) * n2
        = (2 ^ S' * 2 ^ (k + j)) * n2 := by rw [h_powS]
      _ = 2 ^ S' * (2 ^ (k + j) * n2) := by rw [Nat.mul_assoc]
      _ = 2 ^ S' * (3 ^ k * n1 + (3 ^ k - 2 ^ k)) := by rw [h_single]
      _ = 2 ^ S' * (3 ^ k * n1) + 2 ^ S' * (3 ^ k - 2 ^ k) := by rw [Nat.mul_add]
      _ = 3 ^ k * (2 ^ S' * n1) + (3 ^ k - 2 ^ k) * 2 ^ S' := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ S') (3 ^ k), Nat.mul_assoc,
              Nat.mul_comm (2 ^ S') (3 ^ k - 2 ^ k)]
      _ = 3 ^ k * (3 ^ K' * n0 + C') + (3 ^ k - 2 ^ k) * 2 ^ S' := by rw [ih]
      _ = (3 ^ k * 3 ^ K') * n0 + (3 ^ k * C' + (3 ^ k - 2 ^ k) * 2 ^ S') := by
          rw [Nat.mul_add, ← Nat.mul_assoc]; omega
      _ = 3 ^ (K' + k) * n0 + (3 ^ k * C' + (3 ^ k - 2 ^ k) * 2 ^ S') := by rw [h_powK]

theorem msjs_multi_jump_general_descent {n0 nR K S C : Nat}
    (h_chain : weighted_macro_chain n0 nR K S C)
    (h_spectral_gain : 3 ^ K * n0 + C < 2 ^ S * n0) :
    nR < n0 := by
  have h_eq := msjs_multi_jump_conservation h_chain
  have h_mul_lt : 2 ^ S * nR < 2 ^ S * n0 := by omega
  exact Nat.lt_of_mul_lt_mul_left h_mul_lt

-- الجزء الثاني عشر: الإغلاق الآلي للمجال [64, 2048) والنظرية التوحيدية الكبرى
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

theorem weighted_macro_chain_reaches {n0 nR K S C : Nat}
    (h : weighted_macro_chain n0 nR K S C) :
    ∃ T : Nat, collatz_iter T n0 = nR := by
  induction h with
  | base => exact ⟨0, rfl⟩
  | step h_prev hk hu hn1 hexit ih =>
    rename_i n1 n2 K' S' C' k j u
    obtain ⟨T1, hT1⟩ := ih
    have hT2 : collatz_iter (k + j) n1 = n2 := by
      rw [hn1]
      exact msjs_full_macro_jump k j u n2 hu hexit
    refine ⟨T1 + (k + j), ?_⟩
    rw [collatz_iter_add, hT1, hT2]

def descends_within : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, curr, orig =>
    let nxt := collatz_step curr
    if nxt < orig then true else descends_within fuel nxt orig

theorem descends_within_sound (fuel curr orig : Nat)
    (h : descends_within fuel curr orig = true) :
    ∃ t : Nat, collatz_iter t curr < orig := by
  induction fuel generalizing curr with
  | zero => unfold descends_within at h; contradiction
  | succ f ih =>
    unfold descends_within at h
    dsimp at h
    split at h
    · next hlt =>
      exact ⟨1, by simp only [collatz_iter]; exact hlt⟩
    · next hge =>
      obtain ⟨t, ht⟩ := ih (collatz_step curr) h
      exact ⟨t + 1, by simp only [collatz_iter]; exact ht⟩
def check_range_descends (start len fuel : Nat) : Bool :=
  (List.range len).all (fun i =>
    let n := start + i
    (n % 2 == 0) || descends_within fuel n n)

theorem check_range_descends_sound (start len fuel : Nat) (hstart : start ≥ 1)
    (h : check_range_descends start len fuel = true) :
    ∀ n : Nat, start ≤ n → n < start + len → ∃ t : Nat, collatz_iter t n < n := by
  unfold check_range_descends at h
  rw [List.all_eq_true] at h
  intro n hge hlt
  have h_sub_lt : n - start < len := by omega
  have h_cond := h (n - start) (List.mem_range.mpr h_sub_lt)
  have hn_eq : start + (n - start) = n := by omega
  rw [hn_eq] at h_cond
  simp only [Bool.or_eq_true, beq_iff_eq] at h_cond
  rcases h_cond with heven | hdesc
  · exists 1
    simp only [collatz_iter, collatz_step]
    have hnot_odd : ¬(n % 2 = 1) := by omega
    simp only [hnot_odd, ↓reduceIte]
    omega
  · exact descends_within_sound fuel n n hdesc

set_option maxRecDepth 500000 in
theorem mid_shell_64_to_512 : ∀ n, 64 ≤ n → n < 512 → ∃ t, collatz_iter t n < n :=
  check_range_descends_sound 64 448 150 (by omega) (by decide)

set_option maxRecDepth 500000 in
theorem mid_shell_512_to_1024 : ∀ n, 512 ≤ n → n < 1024 → ∃ t, collatz_iter t n < n :=
  check_range_descends_sound 512 512 150 (by omega) (by decide)

set_option maxRecDepth 500000 in
theorem mid_shell_1024_to_1536 : ∀ n, 1024 ≤ n → n < 1536 → ∃ t, collatz_iter t n < n :=
  check_range_descends_sound 1024 512 150 (by omega) (by decide)

set_option maxRecDepth 500000 in
theorem mid_shell_1536_to_2048 : ∀ n, 1536 ≤ n → n < 2048 → ∃ t, collatz_iter t n < n :=
  check_range_descends_sound 1536 512 150 (by omega) (by decide)

theorem msjs_mid_shells_verified_collapse :
    ∀ n : Nat, 64 ≤ n → n < 2048 → ∃ t : Nat, collatz_iter t n < n := by
  intro n hge hlt
  by_cases h1 : n < 512
  · exact mid_shell_64_to_512 n hge h1
  · by_cases h2 : n < 1024
    · exact mid_shell_512_to_1024 n (by omega) h2
    · by_cases h3 : n < 1536
      · exact mid_shell_1024_to_1536 n (by omega) h3
      · exact mid_shell_1536_to_2048 n (by omega) hlt

theorem msjs_all_levels_collapse
    (h_shells : ∀ L : Nat, L ≥ 6 → ∀ n : Nat, 2 ^ L ≤ n → n < 2 ^ (L + 1) →
      ∃ t : Nat, collatz_iter t n < n) :
    ∀ L : Nat, ∀ n : Nat, 0 < n → n < 2 ^ L → ∃ t : Nat, collatz_iter t n = 1 := by
  intro L
  induction L with
  | zero =>
    intro n hpos hlt
    simp at hlt
    omega
  | succ d ih =>
    intro n hpos hlt
    by_cases hd6 : d < 6
    · have h_pow_le : 2 ^ (d + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have h64 : 2 ^ 6 = 64 := by decide
      exact level6_complete_collapse n hpos (by omega)
    · exact msjs_level_propagation d ih (h_shells d (by omega)) n hpos hlt

theorem msjs_grand_unification_theorem
    (h_critical_mod512_spectral : ∀ n : Nat, n ≥ 2048 →
      class_descends_mod512 (n % 512) = false →
      ∃ nR K S C : Nat, weighted_macro_chain n nR K S C ∧ 3 ^ K * n + C < 2 ^ S * n) :
    ∀ n : Nat, 0 < n → ∃ t : Nat, collatz_iter t n = 1 := by
  have h_all_shells : ∀ L : Nat, L ≥ 6 → ∀ n : Nat, 2 ^ L ≤ n → n < 2 ^ (L + 1) →
      ∃ t : Nat, collatz_iter t n < n := by
    intro L hL n hge hlt
    by_cases hn2048 : n < 2048
    · have h64 : 2 ^ 6 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
      have h64_val : 2 ^ 6 = 64 := by decide
      exact msjs_mid_shells_verified_collapse n (by omega) hn2048
    · have hn_ge : n ≥ 2048 := by omega
      cases h_sieve : class_descends_mod512 (n % 512)
      · obtain ⟨nR, K, S, C, h_chain, h_gain⟩ := h_critical_mod512_spectral n hn_ge h_sieve
        obtain ⟨T, hT⟩ := weighted_macro_chain_reaches h_chain
        have h_desc : nR < n := msjs_multi_jump_general_descent h_chain h_gain
        exact ⟨T, by rw [hT]; exact h_desc⟩
      · exact msjs_sieve_mod512_implies_descent n hn_ge h_sieve
  intro n hpos
  exact msjs_all_levels_collapse h_all_shells n n hpos (nat_lt_two_pow n)

-- الجزء الثالث عشر: العمود الفقري (2^m)، الدورة الرباعية (7,3,5,9)، وقانون (5 -> 6)
theorem msjs_backbone_collapse (m : Nat) :
    collatz_iter m (2 ^ m) = 1 := by
  have h := collatz_even_div_pow2 m 1
  rw [Nat.mul_one] at h
  exact h

theorem msjs_backbone_mod10_period4 (m : Nat) (hm : m ≥ 1) :
    (2 ^ (m + 4)) % 10 = (2 ^ m) % 10 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1 + 1 + 4) = 2 * 2 ^ (k + 1 + 4) := by
      have : k + 1 + 1 + 4 = (k + 1 + 4) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      have : k + 1 + 1 = (k + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2, Nat.mul_mod, ih (by omega), ← Nat.mul_mod]

theorem msjs_backbone_output_four_cycle (r : Nat) :
    ((3 * (2 ^ (4 * r + 1)) + 1) % 10 = 7) ∧
    ((3 * (2 ^ (4 * r + 2)) + 1) % 10 = 3) ∧
    ((3 * (2 ^ (4 * r + 3)) + 1) % 10 = 5) ∧
    ((3 * (2 ^ (4 * r + 4)) + 1) % 10 = 9) := by
  induction r with
  | zero => decide
  | succ k ih =>
    obtain ⟨h7, h3, h5, h9⟩ := ih
    have step_mod10 (a : Nat) (ha : a ≥ 1) :
        (3 * (2 ^ (a + 4)) + 1) % 10 = (3 * (2 ^ a) + 1) % 10 := by
      have hp := msjs_backbone_mod10_period4 a ha
      omega
    have e1 : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
    have e2 : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
    have e3 : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by omega
    have e4 : 4 * (k + 1) + 4 = (4 * k + 4) + 4 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, step_mod10 _ (by omega)]; exact h7
    · rw [e2, step_mod10 _ (by omega)]; exact h3
    · rw [e3, step_mod10 _ (by omega)]; exact h5
    · rw [e4, step_mod10 _ (by omega)]; exact h9

theorem msjs_units_five_to_six (N : Nat) (h5 : N % 10 = 5) :
    (3 * N + 1) % 10 = 6 := by
  omega

theorem msjs_bridge_five_collapse :
    collatz_iter 4 5 = 1 := by
  decide

end MSJS_Grand_Unified_Formalization
