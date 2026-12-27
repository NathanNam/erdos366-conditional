import Log93

namespace Spectral93
open Real
noncomputable section

def clip (x y t : ℝ) := max x (min y t)
def one (x y c w : ℝ) : ℝ :=
  let u := clip x y (w/c)
  c*(u-x) + w/2*log (x*y/u^2)

def two (x y c d w : ℝ) : ℝ :=
  let u := clip x y (w/(2*c-d))
  let v := clip x y (w/d)
  2*c*(u-x) + d*(v-u) + w*log (x*y/(u*v))

def Q (c d w f : ℝ) : ℝ :=
  (2/(4/3))*(one (1/5) (4/15) c w + two (4/15) (4/5) c d w +
    one (4/5) 1 c w - w*log f/4)

theorem qlog_0 :
    (-28768212:ℝ)/100000000 ≤ log (3/4) ∧ log (3/4) ≤ (-28768202:ℝ)/100000000 := by
  have hl := log_lo (x:=3/4) (3/4) (287682077/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=3/4) (3/4) (405465113/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_1 :
    (10419032:ℝ)/100000000 ≤ log (800000000/720843003) ∧ log (800000000/720843003) ≤ (10419042:ℝ)/100000000 := by
  have hl := log_lo (x:=800000000/720843003) (800000000/720843003) (588956822/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=800000000/720843003) (800000000/720843003) (104190368/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_2 :
    (22314351:ℝ)/100000000 ≤ log (5/4) ∧ log (5/4) ≤ (22314361:ℝ)/100000000 := by
  have hl := log_lo (x:=5/4) (5/4) (470003634/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=5/4) (5/4) (223143556/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_3 :
    (28768203:ℝ)/100000000 ≤ log (4/3) ∧ log (4/3) ≤ (28768213:ℝ)/100000000 := by
  have hl := log_lo (x:=4/3) (4/3) (405465113/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=4/3) (4/3) (287682077/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_4 :
    (65350584:ℝ)/100000000 ≤ log (32000/16647) ∧ log (32000/16647) ≤ (65350594:ℝ)/100000000 := by
  have hl := log_lo (x:=32000/16647) (32000/16647) (39641302/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=32000/16647) (32000/16647) (653505887/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_5 :
    (248490660:ℝ)/100000000 ≤ log (12) ∧ log (12) ≤ (248490670:ℝ)/100000000 := by
  have hl := log_lo (x:=12) (12) (287682077/1000000000) 4
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=12) (12) (2484906654/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_6 :
    (-7696109:ℝ)/100000000 ≤ log (25/27) ∧ log (25/27) ≤ (-7696099:ℝ)/100000000 := by
  have hl := log_lo (x:=25/27) (25/27) (76961046/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=25/27) (25/27) (616186144/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_7 :
    (36582377:ℝ)/100000000 ≤ log (8000/5549) ∧ log (8000/5549) ≤ (36582387:ℝ)/100000000 := by
  have hl := log_lo (x:=8000/5549) (8000/5549) (327323375/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=8000/5549) (8000/5549) (365823815/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_8 :
    (10536047:ℝ)/100000000 ≤ log (10/9) ∧ log (10/9) ≤ (10536057:ℝ)/100000000 := by
  have hl := log_lo (x:=10/9) (10/9) (587786669/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=10/9) (10/9) (105360520/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_9 :
    (-3485427:ℝ)/100000000 ≤ log (6400/6627) ∧ log (6400/6627) ≤ (-3485417:ℝ)/100000000 := by
  have hl := log_lo (x:=6400/6627) (6400/6627) (34854227/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=6400/6627) (6400/6627) (658292962/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_10 :
    (53187899:ℝ)/100000000 ≤ log (80/47) ∧ log (80/47) ≤ (53187909:ℝ)/100000000 := by
  have hl := log_lo (x:=80/47) (80/47) (161268152/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=80/47) (80/47) (531879037/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_11 :
    (-18509553:ℝ)/100000000 ≤ log (300/361) ∧ log (300/361) ≤ (-18509543:ℝ)/100000000 := by
  have hl := log_lo (x:=300/361) (300/361) (185095488/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=300/361) (300/361) (508051701/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_12 :
    (5129325:ℝ)/100000000 ≤ log (20/19) ∧ log (20/19) ≤ (5129335:ℝ)/100000000 := by
  have hl := log_lo (x:=20/19) (20/19) (641853891/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=20/19) (20/19) (51293299/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_13 :
    (10414974:ℝ)/100000000 ≤ log (28000000/25230529) ∧ log (28000000/25230529) ≤ (10414984:ℝ)/100000000 := by
  have hl := log_lo (x:=28000000/25230529) (28000000/25230529) (588997404/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=28000000/25230529) (28000000/25230529) (104149785/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_14 :
    (-22191246:ℝ)/100000000 ≤ log (100000000/124846203) ∧ log (100000000/124846203) ≤ (-22191236:ℝ)/100000000 := by
  have hl := log_lo (x:=100000000/124846203) (100000000/124846203) (221912422/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=100000000/124846203) (100000000/124846203) (471234767/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_15 :
    (62067145:ℝ)/100000000 ≤ log (12000/6451) ∧ log (12000/6451) ≤ (62067155:ℝ)/100000000 := by
  have hl := log_lo (x:=12000/6451) (12000/6451) (72475693/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=12000/6451) (12000/6451) (620671497/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_16 :
    (10418970:ℝ)/100000000 ≤ log (1280000000/1153349521) ∧ log (1280000000/1153349521) ≤ (10418980:ℝ)/100000000 := by
  have hl := log_lo (x:=1280000000/1153349521) (1280000000/1153349521) (588957443/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=1280000000/1153349521) (1280000000/1153349521) (104189747/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_17 :
    (65349382:ℝ)/100000000 ≤ log (40000/20809) ∧ log (40000/20809) ≤ (65349392:ℝ)/100000000 := by
  have hl := log_lo (x:=40000/20809) (40000/20809) (39653316/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=40000/20809) (40000/20809) (653493873/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_18 :
    (10419178:ℝ)/100000000 ≤ log (3200000000/2883367809) ∧ log (3200000000/2883367809) ≤ (10419188:ℝ)/100000000 := by
  have hl := log_lo (x:=3200000000/2883367809) (3200000000/2883367809) (588955364/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=3200000000/2883367809) (3200000000/2883367809) (104191825/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]


theorem qlog_19 :
    (65349286:ℝ)/100000000 ≤ log (3200000000/1664721601) ∧ log (3200000000/1664721601) ≤ (65349296:ℝ)/100000000 := by
  have hl := log_lo (x:=3200000000/1664721601) (3200000000/1664721601) (39654278/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=3200000000/1664721601) (3200000000/1664721601) (653492911/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

set_option maxHeartbeats 1200000
theorem row1 :
    (27/50:ℝ) ≤ Q (1) (2/3) (5167/12500) (4/3) ∧
    (1247/5000:ℝ) ≤ Q (1) (2/3) (5549/20000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_1.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_4.1, qlog_2.1, qlog_5.2]

theorem row2 :
    (101/200:ℝ) ≤ Q (7/4) (1/2) (21/50) (4/3) ∧
    (27/125:ℝ) ≤ Q (7/4) (1/2) (5549/20000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_6.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_3.1, qlog_7.1, qlog_2.1, qlog_5.2]

theorem row3 :
    (22/25:ℝ) ≤ Q (2) (1) (18/25) (4/3) ∧
    (413/1000:ℝ) ≤ Q (2) (1) (47/100) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_8.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_9.1, qlog_10.1, qlog_2.1, qlog_5.2]

theorem row4 :
    (489/1000:ℝ) ≤ Q (3/2) (1/2) (19/50) (4/3) ∧
    (27/125:ℝ) ≤ Q (3/2) (1/2) (5549/20000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_11.1, qlog_12.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_3.1, qlog_7.1, qlog_2.1, qlog_5.2]

theorem row5 :
    (1263/1000:ℝ) ≤ Q (5/2) (3/2) (5023/5000) (4/3) ∧
    (117/200:ℝ) ≤ Q (5/2) (3/2) (6451/10000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_13.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_14.1, qlog_15.1, qlog_2.1, qlog_5.2]

theorem row6 :
    (1147/500:ℝ) ≤ Q (4) (3) (33961/20000) (4/3) ∧
    (134/125:ℝ) ≤ Q (4) (3) (62427/50000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_16.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_17.1, qlog_2.1, qlog_5.2]

theorem row7 :
    (2943/1000:ℝ) ≤ Q (5) (4) (53697/25000) (4/3) ∧
    (349/250:ℝ) ≤ Q (5) (4) (40801/25000) 12 := by
  constructor
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_18.1, qlog_2.1, qlog_3.2]
  · norm_num [Q,one,two,clip,max_def,min_def]
    linarith only [qlog_0.1, qlog_19.1, qlog_2.1, qlog_5.2]

end
end Spectral93
