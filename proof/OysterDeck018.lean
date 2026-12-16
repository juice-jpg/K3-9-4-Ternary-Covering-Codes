import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck018OKc2592 : Span terminate 2592 2616:=spanProof terminate 2592 24 (by decide +kernel)
theorem OysterDeck018OKc2616 : Span terminate 2616 2640:=spanProof terminate 2616 24 (by decide +kernel)
theorem OysterDeck018OKc2640 : Span terminate 2640 2664:=spanProof terminate 2640 24 (by decide +kernel)
theorem OysterDeck018OKc2664 : Span terminate 2664 2688:=spanProof terminate 2664 24 (by decide +kernel)
theorem OysterDeck018OKc2688 : Span terminate 2688 2712:=spanProof terminate 2688 24 (by decide +kernel)
theorem OysterDeck018OKc2712 : Span terminate 2712 2736:=spanProof terminate 2712 24 (by decide +kernel)
theorem OysterDeck018OK : Span terminate 2592 2736:=(spanJoin (spanJoin OysterDeck018OKc2592 (spanJoin OysterDeck018OKc2616 OysterDeck018OKc2640)) (spanJoin OysterDeck018OKc2664 (spanJoin OysterDeck018OKc2688 OysterDeck018OKc2712)))
end K3.Oyster
